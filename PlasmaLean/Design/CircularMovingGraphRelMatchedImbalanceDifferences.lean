/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceKernel

/-! # First order gain for an average with its two traces subtracted -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}


theorem error_gain {P : Space → E}
    (a : LocallyIntegrable (O.piecewise F G) volume) (m : MeasurableSet O)
    (b : ∀ u v, ‖F v-F u‖ ≤ K * ‖v-u‖) (c : ∀ u v, ‖G v-G u‖ ≤ K * ‖v-u‖)
    (k : 0 ≤ K) (h : 0 < r)
    (e : ∀ w, P w = mean r (O.piecewise F G) w - (G y + fraction r O w • (F y-G y)))
    (d : ‖x-y‖ ≤ 2*r) :
    ‖P x‖ ≤ 4*K*r ∧ ∀ z, ‖x-z‖ ≤ r → ‖P x-P z‖ ≤ 4*K*kernelL1*‖x-z‖ := by
  have u (z : Space) (hz : z ∈ closedBall x (2*r)) : ‖error O F G y z‖ ≤ 4*K*r := by
    have j : ‖z-y‖ ≤ 2*r+2*r := by
      rw [← dist_eq_norm]
      exact (dist_triangle z x y).trans (add_le_add (mem_closedBall.mp hz) (by rwa [dist_eq_norm]))
    exact (norm_error b c O y z).trans ((mul_le_mul_of_nonneg_left j k).trans_eq (by ring))
  have f (z : Space) := mean_error a m h z y
  rw [e,← (f x).2]
  constructor
  · apply mean_norm h
    intro w l
    refine u _ (mem_closedBall.mpr ?_)
    rw [dist_comm,dist_eq_norm]
    linarith
  intro z q
  rw [e,← (f z).2]
  exact (mean_delta h q (f x).1 (f z).1 u).trans_eq (by field_simp)

theorem scalar_gain (e : Squared g) (b : ∀ u v, ‖g v-g u‖ ≤ K*‖v-u‖)
    (k : 0 ≤ K) (h : 0 < r) (d : ‖x-y‖ ≤ 2*r) :
    ‖scalar r g x-g y‖ ≤ 4*K*r ∧
    ∀ z, ‖x-z‖ ≤ r → ‖(scalar r g x-g y)-(scalar r g z-g y)‖ ≤ 4*K*kernelL1*‖x-z‖ := by
  apply error_gain (P:=fun w => scalar r g w-g y) (O:=∅) _ MeasurableSet.empty b b k h _ d
  · simpa using (show LocallyIntegrable g volume from e.smooth.continuous.locallyIntegrable)
  simp [scalar_mean]

theorem fraction_delta (m : MeasurableSet O) (h : 0 < r) (e : ‖x-z‖ ≤ r) :
    ‖fraction r O x-fraction r O z‖ ≤ kernelL1/r * ‖x-z‖ := by
  let f : Space → ℝ := O.indicator (fun _ => 1)
  have i (x : Space) : Integrable (fun y => density r (x-y) • f y) volume ∧
      fraction r O x = mean r f x := by
    have g : (fun y => density r (x-y) • f y) = O.indicator (fun y => density r (x-y)) := by
      ext1 y
      by_cases e : y ∈ O <;> simp [f,e]
    unfold mean
    rw [g,integral_indicator m]
    exact ⟨(shift h x).indicator m,rfl⟩
  have b : ∀ y ∈ closedBall x (2*r), ‖f y‖ ≤ 1 := by
    intro y _
    by_cases n : y ∈ O <;> simp [f,n]
  rw [(i x).2,(i z).2]
  simpa only [mul_one] using mean_delta h e (i x).1 (i z).1 b

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
