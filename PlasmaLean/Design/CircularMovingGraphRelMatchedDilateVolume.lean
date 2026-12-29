/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDilate

/-! # Exact covariance of the pressure terms under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {r R L a b M : ℝ}
variable {I O : Set Space} {x y : Space} {μ : Measure Space} {V : Space → Space}

theorem density_expand (h : 0 < L) (r : ℝ) (x : Space) :
    density (L*r) x = (L^3)⁻¹ * density r (L⁻¹ • x) := by
  have i : ‖L⁻¹ • x‖ / r = ‖x‖ / (L*r) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),div_eq_mul_inv,
      div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [density,height,i,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem scale_integral (h : 0 < L) (f : Space → ℝ) :
    ∫ x, (L^3)⁻¹ * f (L⁻¹ • x) = ∫ y, f y := by
  rw [integral_const_mul,volume.integral_comp_inv_smul,dimension,smul_eq_mul,
    abs_of_pos (pow_pos h 3),inv_mul_cancel_left₀ (by positivity)]

theorem scalar_expand (h : 0 < L) (r : ℝ) (f : Space → ℝ) (x : Space) :
    scalar (L*r) (fun y => f (L⁻¹ • y)) x = scalar r f (L⁻¹ • x) := by
  apply Eq.trans _ (scale_integral h (fun y => f y * density r (L⁻¹ • x-y)))
  apply integral_congr_ae
  filter_upwards with y
  rw [density_expand h,smul_sub,mul_left_comm]

theorem fraction_expand (h : 0 < L) (r : ℝ) (m : MeasurableSet O) (x : Space) :
    fraction (L*r) (expand L O) x = fraction r O (L⁻¹ • x) := by
  have g : MeasurableSet (expand L O) := m.preimage (by fun_prop)
  unfold fraction mass average
  rw [← integral_indicator m,← integral_indicator g]
  apply Eq.trans _ (scale_integral h (O.indicator (fun y => density r (L⁻¹ • x-y))))
  apply integral_congr_ae
  filter_upwards with y
  by_cases t : L⁻¹ • y ∈ O
  · rw [indicator_of_mem (show y ∈ expand L O from t),indicator_of_mem t,
      density_expand h,smul_sub]
  rw [indicator_of_notMem (show y ∉ expand L O from t),indicator_of_notMem t,mul_zero]

theorem trial_expand (h : 0 < L) (r a b : ℝ) (f g : Space → ℝ)
    (i : MeasurableSet I) (o : MeasurableSet O) (x : Space) :
    trial (L*r) (expand L I) (expand L O) a b (fun y => f (L⁻¹ • y)) (fun y => g (L⁻¹ • y)) x =
      trial r I O a b f g (L⁻¹ • x) := by
  simp only [trial,transition,fraction_expand h r i,fraction_expand h r o,scalar_expand h]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
