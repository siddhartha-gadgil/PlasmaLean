/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakBellman

/-! # A speed margin before constructing any trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


def Slow (m : Fin 6 → ℝ) (L : ℝ) (v : ℝ≥0) :=
  ∀ i p, ‖p‖ ≤ L → ‖V (m i) p‖ ≤ (v:ℝ)

private theorem one_speed {m : ℝ} (pm : 0 < m) (L : ℝ) :
    ∃ v : ℝ≥0, v < 1 ∧ ∀ p, ‖p‖ ≤ L → ‖V m p‖ ≤ (v:ℝ) := by
  have c := (V_smooth pm).continuous.norm
  have n : (closedBall (0:Space) |L|).Nonempty := ⟨0,mem_closedBall_self (abs_nonneg _)⟩
  obtain ⟨p,_,h⟩ := (isCompact_closedBall _ _).exists_isMaxOn n c.continuousOn
  refine ⟨‖V m p‖₊,?_,?_⟩
  · change ‖V m p‖ < (1:ℝ)
    exact Pulse.Retarded.sublight pm p
  intro y hy
  exact h (mem_closedBall_zero_iff.mpr (hy.trans (le_abs_self _)))

theorem subluminal (pm : ∀ i, 0 < m i) (L : ℝ) :
    ∃ v : ℝ≥0, v < 1 ∧ Slow m L v := by
  choose v hv k using fun i => one_speed (pm i) L
  obtain ⟨j,_,w⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  exact ⟨v j,hv j,fun i y hy => (k i y hy).trans (NNReal.coe_le_coe.mpr
    (w i (Finset.mem_univ _)))⟩

theorem crossing {g : ℝ → ℝ} (c : Continuous g) (st : s ≤ t) (a : g s < L)
    (b : L ≤ g t) :
    ∃ r ∈ Icc s t, g r = L ∧ ∀ y ∈ Icc s r, g y ≤ L := by
  let U := Icc s t ∩ g ⁻¹' {L}
  have h : IsCompact U := isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc st c.continuousOn
    (show L ∈ Icc (g s) (g t) from ⟨a.le,b⟩)
  obtain ⟨x,⟨hx,e⟩,j⟩ := h.exists_isLeast ⟨r,hr,eq⟩
  refine ⟨x,hx,e,?_⟩
  intro y hy
  by_contra! u
  obtain ⟨w,hw,b⟩ := intermediate_value_Icc hy.1 c.continuousOn
    (show L ∈ Icc (g s) (g y) from ⟨a.le,u.le⟩)
  have q := j (show w ∈ U from ⟨⟨hw.1,hw.2.trans (hy.2.trans hx.2)⟩,b⟩)
  exact u.ne (by rw [← le_antisymm hw.2 (hy.2.trans q),b])

theorem slow_leg (c : Slow m L v) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (D H : Flight.Field) (z : Phase)
    (safe : ∀ r ∈ Icc s t, ‖(run m q pm D H s r z).2.2‖ ≤ L) :
    LipschitzOnWith v (fun r => (run m q pm D H s r z).1) (Icc s t) := by
  let d := lorentz (q z.2.1) D H (pm z.2.1)
  let x := (z.1,z.2.2)
  have u (r : ℝ) : HasDerivAt (fun a => (d.run s a x).1) (V (m z.2.1) (d.run s r x).2) r :=
    (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt r (d.ode s r x)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le (fun r _ => (u r).differentiableAt)
    (fun r hr => by rw [(u r).deriv]; exact c _ _ (safe r hr)) hy hx

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
