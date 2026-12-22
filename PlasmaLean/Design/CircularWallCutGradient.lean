/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInwardBulk

/-! # Gradient control for localized scalar tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem cut_gradient {f χ : Space → ℝ} (cf : ContDiff ℝ 2 f) (cc : ContDiff ℝ 2 χ)
    {M : ℝ} (pm : 0 < M) (bd : ∀ x, |χ x| ≤ M ∧ ‖fderiv ℝ χ x‖ ≤ M) (x : Space) :
    ‖_root_.gradient (χ * f) x‖^2 ≤ 2*M^2*(‖_root_.gradient f x‖^2 + ‖f x‖^2) := by
  have eq (g : Space → ℝ) : ‖_root_.gradient g x‖ = ‖fderiv ℝ g x‖ :=
    (InnerProductSpace.toDual ℝ Space).symm.norm_map _
  rw [eq,eq,fderiv_mul (cc.differentiable (by norm_num) x) (cf.differentiable (by norm_num) x)]
  have a := mul_le_mul_of_nonneg_right (bd x).1 (norm_nonneg (fderiv ℝ f x))
  have b := mul_le_mul_of_nonneg_left (bd x).2 (norm_nonneg (f x))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
  rw [norm_smul,norm_smul,Real.norm_eq_abs (χ x)]
  apply le_trans (pow_le_pow_left₀ (by positivity) (add_le_add a b) 2)
  nlinarith [mul_nonneg (pow_nonneg pm.le 2) (sq_nonneg (‖fderiv ℝ f x‖ - ‖f x‖))]

theorem cut_zero {f χ : Space → ℝ} (_cf : ContDiff ℝ 2 f) (_cc : ContDiff ℝ 2 χ)
    {x : Space} (off : x ∉ tsupport χ) : _root_.gradient (χ * f) x = 0 := by
  have e : χ * f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with y hy
    simp [hy]
  rw [e.gradient_eq]
  simp [_root_.gradient]

theorem cut_one {f χ : Space → ℝ} (_cf : ContDiff ℝ 2 f) (_cc : ContDiff ℝ 2 χ)
    {x : Space} (one : χ =ᶠ[𝓝 x] fun _ => 1) :
    _root_.gradient (χ * f) x = _root_.gradient f x := by
  apply Filter.EventuallyEq.gradient_eq
  filter_upwards [one] with y hy
  simp [hy]

end Persist

end PlasmaLean.Circular.Construction.Flow
