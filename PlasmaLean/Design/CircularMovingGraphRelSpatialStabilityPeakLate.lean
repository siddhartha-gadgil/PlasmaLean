/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDriven

/-! # Momentum confinement controlled by the jump of the planar field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D K M P Z : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {v₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {Y : Screen} {l r : Seed (charges e)}


/-- Subtract the constant magnetic background in the estimates, while
retaining its full action in the prelimit Lorentz force. The late index
may depend on the full field, the momentum estimate only on its jump. -/
theorem Realization.offset_late (a : Realization T e M P D Z L d par angle H l r)
    (f : Fits l M P) (j : Fits r M P) {b : Space} (h : ∀ x, ‖H x - b‖ ≤ K) :
    let A := K+drivenEnvelope e M P K T par+1
    let i := a.z ∘ a.φ
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      (∀ x ∈ closedBall (0:Space) (a.R+T), ‖(E (a.k (i n)) a.pt.le (a.u (i n))).val t x‖ ≤ A ∧
        ‖(B (a.k (i n)) a.pt.le noField (a.u (i n))).val t x - Line.transverse b‖ ≤ A) ∧
      (∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 (P+‖charges e‖*A*t) → a.f (i n) t y = 0) := by
  intro A i
  have pr : 0 ≤ a.R := by linarith [a.space,a.span,a.pz,a.pt]
  have done : ∀ᶠ n in atTop, a.t (i n) = T := a.full.mono fun _ j => j.1
  have lim : Tendsto (a.t ∘ i) atTop (𝓝 T) := tendsto_const_nhds.congr' (done.mono fun _ e => e.symm)
  have bound := a.offset_driven f j h
  filter_upwards [done,stopped_bound (fun n => (a.stop (i n)).pos.le)
    (fun n => (a.stop (i n)).le) lim a.conv bound (a.R+T)] with n eq m
  have both (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ closedBall (0:Space) (a.R+T)) :
      ‖(E (a.k (i n)) a.pt.le (a.u (i n))).val t x‖ ≤ A ∧
        ‖(B (a.k (i n)) a.pt.le noField (a.u (i n))).val t x - Line.transverse b‖ ≤ A := by
    have l : |⟪x,axis⟫| ≤ a.R+T := by
      have k := abs_real_inner_le_norm x axis
      rw [axis_norm,mul_one] at k
      exact k.trans (mem_closedBall_zero_iff.mp hx)
    have c : |⟪x,axis⟫|+t+a.h (i n) ≤ a.W := by
      linarith [a.wide,ht.1,ht.2,a.small (i n)]
    obtain ⟨e,w⟩ := (a.run (i n)).planar (a.unit _) (a.small _) a.tangent a.wide ht hx
    have z := m t (by rwa [eq]) _ l
    have d := free_offset a.v (a.unit (i n)) h ht.1 c
    unfold A
    rw [e,w,(Line.split _ _ _).1,(Line.split _ _ _).2,add_assoc K,add_sub_right_comm]
    exact ⟨(norm_add_le _ _).trans (add_le_add d.1 z.1),
      (norm_add_le _ _).trans (add_le_add d.2 z.2)⟩
  intro t ht
  refine ⟨both t ht,?_⟩
  have w := momentum masses_pos (E (a.k (i n)) a.pt.le (a.u (i n)))
    (B (a.k (i n)) a.pt.le noField (a.u (i n))) (g:=fun _ => ‖charges e‖*A)
    a.src a.measurable (a.pd _) pr continuous_const
    (fun s hs x hx => mul_le_mul_of_nonneg_left (both s hs x hx).1 (norm_nonneg _))
    a.start.spatial a.start.momentum (a.run (i n)).equation ht
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at w
  exact w

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
