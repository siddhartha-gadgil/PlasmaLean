/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationTube

/-! # A modulus of the propagator uniform in the angular exposure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

include l

theorem free_response (i : Fin 6) (p : 0 < δ) :
    ∃ a > (0:ℝ), ∀ s ∈ Icc (0:ℝ) a, ∀ t ≥ (0:ℝ),
      ‖free s (response l i t) - response l i t‖ ≤ δ * min 1 t := by
  obtain ⟨c,h,k⟩ := transient_near l i (half_pos p)
  obtain ⟨r,j,g⟩ := free_curve (continuous l i) (saturation l i)
    (mul_pos p (lt_min zero_lt_one h))
  refine ⟨min c r,lt_min h j,?_⟩
  intro s hs t ht
  rcases le_total t (min 1 c) with u|u
  · have b := (le_min_iff.mp u).2
    rw [response_eq l i ht,free_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg ht,min_eq_right (le_min_iff.mp u).1,mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ ht
    have v := k t ⟨ht,b⟩ 0 ⟨le_rfl,h.le⟩
    rw [free_zero,norm_sub_rev] at v
    refine (norm_sub_le_norm_sub_add_norm_sub _ (scatter l i) _).trans ?_
    exact (add_le_add (k _ ⟨ht,b⟩ s (Icc_subset_Icc_right (min_le_left ..) hs)) v).trans_eq
      (add_halves δ)
  exact (g s (Icc_subset_Icc_right (min_le_right ..) hs) t ht).trans
    (mul_le_mul_of_nonneg_left (le_min (min_le_left ..) u) p.le)

def deficit (α : Fin 6 → ℝ) (s : ℝ) :=
  response l 0 (α 0*s) + response l 2 (α 2*s)

theorem free_deficit (p : 0 < δ) :
    ∃ a > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ t ∈ Ioc (0:ℝ) a, ∀ s ∈ Ioc (0:ℝ) t,
      ‖free (t-s) (deficit l α s) - deficit l α s‖ ≤
        δ * min 1 ((α 0+α 2)*t) := by
  obtain ⟨c,q,h⟩ := free_response l 0 (half_pos p)
  obtain ⟨r,j,g⟩ := free_response l 2 (half_pos p)
  refine ⟨min c r,lt_min q j,?_⟩
  intro α hp t ht s hs
  have b : t-s ∈ Icc (0:ℝ) (min c r) :=
    ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
  have x := h _ (Icc_subset_Icc_right (min_le_left ..) b) _ (mul_nonneg (hp 0) hs.1.le)
  have y := g _ (Icc_subset_Icc_right (min_le_right ..) b) _ (mul_nonneg (hp 2) hs.1.le)
  have i := hp 0
  have k := hp 2
  rw [deficit,map_add,add_sub_add_comm]
  refine (norm_add_le ..).trans ((add_le_add x y).trans ?_)
  have m (n : Fin 6) (e : α n ≤ α 0 + α 2) := mul_le_mul_of_nonneg_left
    (min_le_min (le_refl (1:ℝ)) (mul_le_mul e hs.2 hs.1.le (by positivity))) (half_pos p).le
  exact (add_le_add (m 0 (by linarith)) (m 2 (by linarith))).trans_eq
    (by rw [← add_mul,add_halves])

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
