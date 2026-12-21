/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sign of the circulation kernel for an external meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Set intervalIntegral

def factor (θ t : ℝ) := (1 - cos θ) * (1 + cos t)

def kernel (θ t : ℝ) := ((√(1 + 2 * factor θ t))^3)⁻¹ * (factor θ t - 1)

theorem factor_nonneg (θ t : ℝ) : 0 ≤ factor θ t :=
  mul_nonneg (sub_nonneg.mpr (cos_le_one θ)) (by linarith [neg_one_le_cos t])

theorem kernel_continuous : Continuous (Function.uncurry kernel) := by
  have c : Continuous (Function.uncurry factor) := by
    change Continuous (fun p : ℝ × ℝ => (1 - cos p.1) * (1 + cos p.2))
    fun_prop
  have nz (p : ℝ × ℝ) : (√(1 + 2 * Function.uncurry factor p))^3 ≠ 0 := by
    have h : 0 ≤ Function.uncurry factor p := factor_nonneg p.1 p.2
    positivity
  exact (((continuous_const.add (continuous_const.mul c)).sqrt.pow 3).inv₀ nz).mul
    (c.sub continuous_const)

private def C := ((√3)^3)⁻¹

private theorem kernel_bound (θ t : ℝ) : kernel θ t ≤ C * (factor θ t - 1) := by
  have h := factor_nonneg θ t
  unfold kernel C
  rcases le_total (factor θ t) 1 with ha | ha
  · exact mul_le_mul_of_nonpos_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (by linarith)) 3)) (sub_nonpos.mpr ha)
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (by linarith)) 3)) (sub_nonneg.mpr ha)

private theorem kernel_strict (θ : ℝ) : kernel θ π < C * (factor θ π - 1) := by
  have h : C < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by simpa using sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)) (by norm_num)
  simpa [kernel, factor] using h

private theorem angular_bound (θ : ℝ) :
    (∫ t in (0:ℝ)..2*π, kernel θ t) < (-C * (2*π)) * cos θ := by
  have ck : Continuous (kernel θ) := by
    have p : Continuous (fun t : ℝ => (θ,t)) := by fun_prop
    exact kernel_continuous.comp (f := fun t : ℝ => (θ,t)) p
  have cf : Continuous (factor θ) := by unfold factor; fun_prop
  apply lt_of_lt_of_eq (integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun t => C * (factor θ t - 1)) two_pi_pos ck.continuousOn
    ((continuous_const.mul (cf.sub continuous_const)).continuousOn)
    (fun t _ => kernel_bound θ t) ⟨π,⟨pi_pos.le,by linarith [pi_pos]⟩,kernel_strict θ⟩)
  rw [integral_const_mul, integral_sub (cf.intervalIntegrable _ _) intervalIntegrable_const]
  unfold factor
  rw [integral_const_mul, integral_add intervalIntegrable_const (continuous_cos.intervalIntegrable _ _),
    integral_cos, sin_two_pi, sin_zero, integral_const, smul_eq_mul]
  ring

/-- Compare the inverse-cube weight to its value at the sign change.
The bound integrates to zero and is strict near the opposite point on the coil. -/
theorem negative_mean :
    (∫ θ in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, kernel θ t) < 0 := by
  have ck : Continuous (fun θ => ∫ t in (0:ℝ)..2*π, kernel θ t) :=
    continuous_parametric_intervalIntegral_of_continuous' kernel_continuous _ _
  apply lt_of_lt_of_eq (integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun θ => (-C * (2*π)) * cos θ) two_pi_pos ck.continuousOn
    (continuous_const.mul continuous_cos).continuousOn
    (fun θ _ => (angular_bound θ).le) ⟨0,left_mem_Icc.mpr two_pi_pos.le,angular_bound 0⟩)
  rw [integral_const_mul, integral_cos, sin_two_pi, sin_zero, sub_zero, mul_zero]

end PlasmaLean.Circular.CoilControl
