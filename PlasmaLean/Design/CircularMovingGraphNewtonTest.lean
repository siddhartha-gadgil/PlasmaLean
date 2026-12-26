/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNewtonSmooth
public import PlasmaLean.Design.CircularMovingGraphLebesgue
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Approximate identity at Lebesgue points in three dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace Smooth
open Fields.QSRank Forms Vacuum
open scoped RealInnerProductSpace

def atScale (y : Space) (r : ℝ) (x : Space) := r⁻¹ * F (r⁻¹ • (x-y))

theorem scale_regular (y : Space) (r : ℝ) : ContDiff ℝ 3 (atScale y r) :=
  contDiff_const.mul (regular.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := y)))))

theorem scale_grad (y : Space) (r : ℝ) :
    gradient (atScale y r) = fun x => r⁻¹ ^ 2 • Y (r⁻¹ • (x-y)) := by
  funext x
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  unfold atScale
  have a := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul r⁻¹
  have h := hasGradientAt_iff_hasFDerivAt.mp
    ((regular.differentiable (by norm_num) (r⁻¹ • (x-y))).hasGradientAt)
  rw [grad] at h
  have e := (h.comp x a).const_smul r⁻¹
  erw [e.fderiv]
  simp [real_inner_smul_left]
  ring

theorem scale_div (y : Space) (r : ℝ) (x : Space) :
    fieldDiv (gradient (atScale y r)) x = -scaled G y r x := by
  rw [scale_grad]
  have a := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul r⁻¹
  have d := (((regular_Y.differentiable (by norm_num) (r⁻¹ • (x-y))).hasFDerivAt.comp x a).const_smul
    (r⁻¹ ^ 2)).fderiv
  rw [scaled,← mul_neg,← div_Y,fieldDiv,fieldDiv]
  erw [d]
  simp [divOp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def probe (y : Space) (r R : ℝ) := atScale y r - atScale y R

theorem scale_out {y x : Space} {r : ℝ} (pr : 0 < r) (hx : r ≤ ‖x-y‖) :
    atScale y r x = 1 / ‖x-y‖ := by
  have b : 1 ≤ ‖r⁻¹ • (x-y)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le),le_inv_mul_iff₀ pr,mul_one]
    exact hx
  rw [atScale,outside b,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pr.le)]
  have := pr.trans_le hx
  field_simp

theorem probe_support (y : Space) {r R : ℝ} (pr : 0 < r) (le : r ≤ R) :
    tsupport (probe y r R) ⊆ closedBall y R := by
  apply closure_minimal _ isClosed_closedBall
  intro x h
  rw [mem_closedBall,dist_eq_norm]
  by_contra! hx
  exact h (by rw [probe,Pi.sub_apply,scale_out pr (le.trans hx.le),
    scale_out (pr.trans_le le) hx.le,sub_self])

theorem probe_regular (y : Space) (r R : ℝ) : ContDiff ℝ 3 (probe y r R) :=
  (scale_regular y r).sub (scale_regular y R)

theorem probe_div (y : Space) (r R : ℝ) (x : Space) :
    fieldDiv (gradient (probe y r R)) x = scaled G y R x - scaled G y r x := by
  have c (s : ℝ) : ContDiff ℝ 1 (gradient (atScale y s)) := by
    rw [scale_grad]
    exact (contDiff_const (c := s⁻¹ ^ 2)).smul ((regular_Y.of_le (by norm_num)).comp
      ((contDiff_const (c := s⁻¹)).smul (contDiff_id.sub (contDiff_const (c := y)))))
  have e : gradient (probe y r R) = gradient (atScale y r) - gradient (atScale y R) := by
    funext z
    unfold probe _root_.gradient
    rw [fderiv_sub ((scale_regular y r).differentiable (by norm_num) z)
      ((scale_regular y R).differentiable (by norm_num) z),map_sub]
    rfl
  rw [e,← neg_neg (scaled G y R x),← neg_neg (scaled G y r x),← scale_div,← scale_div]
  unfold fieldDiv divOp
  rw [fderiv_sub ((c r).differentiable one_ne_zero x) ((c R).differentiable one_ne_zero x)]
  simp [Finset.sum_sub_distrib]
  ring

end Smooth
end PlasmaLean.Circular.CoilControl.Newtonian
