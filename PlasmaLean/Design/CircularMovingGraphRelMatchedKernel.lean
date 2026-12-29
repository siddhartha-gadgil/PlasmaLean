/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelAverage

/-! # The normalized three-dimensional exponential mollifier -/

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
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}

def height (r : ℝ) (x : Space) := 1 - (‖x‖ / r)^2
def bump (x : Space) := expNegInvGlue (height 1 x)
def factor := (∫ x, bump x)⁻¹
def density (r : ℝ) (x : Space) := factor / r^3 * expNegInvGlue (height r x)

theorem smooth_height (r : ℝ) : ContDiff ℝ ∞ (height r) := by
  unfold height
  simp only [div_pow]
  exact contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const _)

theorem height_pos (p : 0 < r) : 0 < height r x ↔ ‖x‖ < r := by
  rw [height,sub_pos]
  have h := div_nonneg (norm_nonneg x) p.le
  rw [← div_lt_one p]
  constructor <;> intro t <;> nlinarith

theorem height_nonpos (p : 0 < r) : height r x ≤ 0 ↔ r ≤ ‖x‖ :=
  le_iff_le_iff_lt_iff_lt.mpr (height_pos p)

theorem smooth_bump : ContDiff ℝ ∞ bump :=
  (weighted _).smooth (smooth_height 1)

theorem compact_bump : HasCompactSupport bump := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) ?_
  intro x hx
  exact expNegInvGlue.zero_of_nonpos ((height_nonpos zero_lt_one).mpr
    (le_of_not_ge (fun a => hx (mem_closedBall_zero_iff.mpr a))))

theorem factor_pos : 0 < factor :=
  inv_pos.mpr (integral_pos_of_integrable_nonneg_ne_zero smooth_bump.continuous
    (smooth_bump.continuous.integrable_of_hasCompactSupport compact_bump)
    (fun _ => expNegInvGlue.nonneg _) (x:=0) (expNegInvGlue.pos_of_pos
      ((height_pos zero_lt_one).mpr (by simp))).ne')

theorem weighted_density (r : ℝ) : Weighted (height r) (density r) :=
  (weighted _).mul contDiff_const

theorem smooth (r : ℝ) : ContDiff ℝ ∞ (density r) :=
  (weighted_density r).smooth (smooth_height r)

theorem nonneg (p : 0 < r) (x : Space) : 0 ≤ density r x :=
  mul_nonneg (div_nonneg factor_pos.le (by positivity)) (expNegInvGlue.nonneg _)

theorem positive (p : 0 < r) (b : ‖x‖ < r) : 0 < density r x :=
  mul_pos (div_pos factor_pos (by positivity)) (expNegInvGlue.pos_of_pos
    ((height_pos p).mpr b))

theorem zero (p : 0 < r) (e : r ≤ ‖x‖) : density r x = 0 :=
  (weighted_density r).zero ((height_nonpos p).mpr e)

theorem compact (p : 0 < r) : HasCompactSupport (density r) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 r) ?_
  intro x hx
  exact zero p (le_of_not_ge (fun a => hx (mem_closedBall_zero_iff.mpr a)))

theorem dimension : Module.finrank ℝ Space = 3 := by simp [Space]

theorem probability (p : 0 < r) : ∫ x, density r x = 1 := by
  have e (x : Space) : density r x = factor / r^3 * bump (r⁻¹ • x) := by
    simp [density,bump,height,norm_smul,Real.norm_eq_abs,abs_of_pos p,div_eq_mul_inv,mul_comm]
  simp only [e,integral_const_mul]
  rw [volume.integral_comp_inv_smul,dimension,abs_of_pos (pow_pos p 3),smul_eq_mul]
  have i : 0 < ∫ x, bump x := inv_pos.mp factor_pos
  unfold factor
  field_simp

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
