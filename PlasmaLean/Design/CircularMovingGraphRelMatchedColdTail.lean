/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedCoolingCap

/-! # Cold suppression at the exponential mollifier tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {s t A B : ℝ}

/-- The reference mollifier at normalized inward distance `s`,
up to its fixed normalizing constant. -/
def tail (s : ℝ) := Real.exp (-(s * (2-s))⁻¹)

theorem tail_pos (s : ℝ) : 0 < tail s := Real.exp_pos _

theorem inv_scale_tail (h : s ∈ Ioc (0:ℝ) 1) :
    1 ≤ 2 * ((s*(2-s))⁻¹ * s) ∧ (s*(2-s))⁻¹ * s ≤ 1 := by
  have b : 1 ≤ 2-s := by linarith [h.2]
  have t := zero_lt_one.trans_le b
  rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ h.1.ne',mul_one]
  exact ⟨by rw [← div_eq_mul_inv,le_div_iff₀ t]; linarith [h.1],
    inv_le_one_of_one_le₀ b⟩

theorem cold_suppression (h : s ∈ Ioc (0:ℝ) 1) (m : t ∈ Ioc (0:ℝ) 1)
    (a : 0 < A) (u : t ≤ A * tail s) :
    cold t ≤ (2*(A+30)) ^ 6 * s^6 := by
  have e := Real.log_le_log m.1 u
  rw [Real.log_mul a.ne' (tail_pos s).ne',tail,Real.log_exp] at e
  have b := (slow_range (Ioc_subset_Icc_self m)).1
  have r : (s*(2-s))⁻¹ ≤ (A+30)*slow t := by
    nlinarith [log_slow m,Real.log_le_sub_one_of_pos a]
  rw [cold,← mul_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans b))
  rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le b)]
  nlinarith [(inv_scale_tail h).1,mul_le_mul_of_nonneg_right r h.1.le]

theorem tail_log (h : s ∈ Ioc (0:ℝ) 1) (m : t ∈ Ioc (0:ℝ) 1)
    (a : 0 < A) (l : A * s^6 * tail s ≤ t) :
    ‖Real.log t‖ * s ≤ |Real.log A| + 7 := by
  have p := h.1
  have e := Real.log_le_log (mul_pos (mul_pos a (pow_pos p 6)) (tail_pos s)) l
  rw [Real.log_mul (by positivity) (tail_pos s).ne',Real.log_mul a.ne' (by positivity),
    Real.log_pow,tail,Real.log_exp] at e
  have j := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at j
  have k := mul_le_mul_of_nonneg_right j p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne',one_mul] at k
  rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos m.1.le m.2)]
  push_cast at e
  nlinarith [(inv_scale_tail h).2,mul_le_mul_of_nonneg_right e p.le,
    mul_le_mul_of_nonneg_left h.2 (abs_nonneg (Real.log A)),
    mul_le_mul_of_nonneg_right (neg_le_abs (Real.log A)) p.le]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
