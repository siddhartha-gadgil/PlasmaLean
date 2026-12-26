/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEnergyGradientMollify

/-! # Energy estimates for the cutoff of a decaying potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Metric
open CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

private theorem square_pair (u b : Space → ℝ) (cu : ContDiff ℝ 1 u) (cb : ContDiff ℝ 1 b)
    (x v : Space) :
    ‖fderiv ℝ (u*u + b*b) x (u x • v)‖ ≤
      (u*u + b*b) x * (2 * (‖fderiv ℝ u x v‖ + ‖fderiv ℝ b x v‖)) := by
  have du := cu.differentiable one_ne_zero x
  have db := cb.differentiable one_ne_zero x
  have eq : fderiv ℝ (u*u + b*b) x (u x • v) =
      (2*u x*u x) * fderiv ℝ u x v + (2*u x*b x) * fderiv ℝ b x v := by
    rw [fderiv_add (du.mul du) (db.mul db),fderiv_mul du du,fderiv_mul db db]
    simp only [map_smul,smul_eq_mul,add_apply,smul_apply]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (2*u x*u x),norm_mul (2*u x*b x),Real.norm_eq_abs (2*u x*u x),Real.norm_eq_abs (2*u x*b x)]
  have hu : |2*u x*u x| ≤ 2*(u x*u x+b x*b x) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x),sq_nonneg (b x)]
  have hb : |2*u x*b x| ≤ 2*(u x*u x+b x*b x) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x+b x),sq_nonneg (u x-b x)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans ?_
  simp only [Pi.add_apply,Pi.mul_apply]
  exact le_of_eq (by ring)

theorem truncated_estimate {u b : Space → ℝ} (cu : ContDiff ℝ 1 u) (cb : ContDiff ℝ 1 b)
    {C : ℝ} (hc : ∀ t : ℝ, ‖deriv CoilControl.SmoothBoundary.ramp t‖ * t ≤ C)
    {t : ℝ} (pt : 0 ≤ t) (x v : Space) :
    ‖fderiv ℝ (u * cutoff (u*u + b*b) t) x v‖ ≤
      C * (2 * (‖fderiv ℝ u x v‖ + ‖fderiv ℝ b x v‖)) + ‖fderiv ℝ u x v‖ := by
  have cs : ContDiff ℝ 1 (u*u + b*b) := (cu.mul cu).add (cb.mul cb)
  have h := cutoff_control cs hc (by positivity) (square_pair u b cu cb x v) pt
  rw [map_smul] at h
  rw [fderiv_mul (cu.differentiable one_ne_zero x) ((cutoff_reg cs t).differentiable one_ne_zero x)]
  simp only [add_apply,smul_apply]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (CoilControl.SmoothBoundary.ramp_bound _)

end PlasmaLean.Circular.Construction.Flow.Persist
