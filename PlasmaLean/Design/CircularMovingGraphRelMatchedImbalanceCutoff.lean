/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceWeak
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayWeak

/-! # Zero force and torque for locally constant cuts of the compact difference -/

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
variable {x : Space}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


namespace Tubes
variable (t : Tubes P r) {χ : Space → ℝ}
  (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (w : tsupport χ ⊆ v.W)
  (l : ∀ x ∈ cthickening r (faces v), fderiv ℝ χ x = 0)
include t c l

theorem local_test (e : Space) {ψ : Space → ℝ} (j : ContDiff ℝ 1 ψ) (x : Space) :
    ⟪tensor J r χ x e,gradient ψ x⟫ =
      fderiv ℝ (fun y => χ y * ψ y) x (stress J r x e - reference v x e) := by
  by_cases m : x ∈ cthickening r (faces v)
  · rw [tensor,real_inner_smul_left,real_inner_comm,inner_gradient_left]
    erw [fderiv_mul (c.differentiable one_ne_zero x) (j.differentiable one_ne_zero x)]
    rw [l x m,smul_zero,add_zero,smul_apply,smul_eq_mul]
  rw [tensor,stress_off J t.positive m,sub_self,smul_zero,inner_zero_left,map_zero]

include k w
theorem local_balanced {V : Space → Space} (a : Ray.Load V)
    (f : ∀ x, V x = χ x • P.total r x) : Ray.Balanced V := by
  refine Ray.balanced_of_weak a (P.tensor_integrable t.positive c.continuous k)
    (tensor_compact J r k) (tensor_symm J r χ) ?_
  intro e ψ j m
  have u := t.weak e (ψ:=fun x => χ x*ψ x) (c.mul j) k.mul_right
    (tsupport_mul_subset_left.trans w)
  simp_rw [t.local_test c l e j,f,real_inner_smul_left]
  apply Eq.trans _ u
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  ring

end Tubes

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
