/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionTrace


/-! # A quadratic Taylor bound along a complex displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

theorem lip_of_second {P : Angles → Angles} {x h : Angles} {J : ℝ}
    (diff : ∀ y ∈ segment ℝ x (x+h), DifferentiableAt ℂ (fderiv ℂ P) y)
    (bd : ∀ y ∈ segment ℝ x (x+h), ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ J) :
    ∀ y ∈ segment ℝ x (x+h), ‖fderiv ℂ P y - fderiv ℂ P x‖ ≤ J * ‖y-x‖ :=
  fun _ hy => (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le diff bd
    (left_mem_segment ℝ _ _) hy

theorem taylor_estimate {P : Angles → Angles} {x h : Angles} {J : ℝ}
    (diff : ∀ y ∈ segment ℝ x (x+h), DifferentiableAt ℂ P y)
    (lip : ∀ y ∈ segment ℝ x (x+h), ‖fderiv ℂ P y - fderiv ℂ P x‖ ≤ J * ‖y-x‖)
    (pj : 0 ≤ J) :
    ‖P (x+h) - (P x + fderiv ℂ P x h)‖ ≤ J * ‖h‖^2 := by
  let L := fderiv ℂ P x
  let R := fun y => P y - L y
  have dr (y) (hy : y ∈ segment ℝ x (x+h)) :
      HasFDerivAt R (fderiv ℂ P y - L) y :=
    (diff y hy).hasFDerivAt.fun_sub L.hasFDerivAt
  have bd (y) (hy : y ∈ segment ℝ x (x+h)) : ‖fderiv ℂ R y‖ ≤ J * ‖h‖ := by
    rw [(dr y hy).fderiv]
    have r := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hy)
    rw [dist_comm x,dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at r
    exact (lip y hy).trans (mul_le_mul_of_nonneg_left r pj)
  have step := (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (dr y hy).differentiableAt) bd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [show R (x+h) - R x = P (x+h) - (P x + fderiv ℂ P x h) by
    unfold R L; rw [map_add]; abel,add_sub_cancel_left,mul_assoc,← sq] at step
  exact step

end PlasmaLean.Circular.Construction.Flow.RotationSeries
