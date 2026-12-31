/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedCooling

/-! # A phase bound uniform all the way to zero mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {a : E → ℝ} {s : ℝ}

def ceiling : ℝ := 1

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem cold_bound (h : s ∈ Icc (0:ℝ) 1) :
    s / cold s ^ 5 ≤ ceiling := by
  rcases h.1.eq_or_lt with e|p
  · rw [← e,zero_div]
    exact ceiling_pos.le
  have b := zero_lt_one.trans_le (slow_range h).1
  have e : Real.log (slow s ^ 30 * s) ≤ 0 := by
    rw [Real.log_mul (pow_pos b 30).ne' p.ne',Real.log_pow]
    push_cast
    have k : switch s ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
    have m := mul_le_mul_of_nonpos_right k (Real.log_nonpos h.1 h.2)
    refine (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos b) (by norm_num : (0:ℝ) ≤ 30)) _).trans ?_
    unfold slow
    linarith only [m]
  rw [cold,← pow_mul,inv_pow,div_inv_eq_mul,mul_comm]
  exact (Real.log_nonpos_iff (by positivity : 0 ≤ slow s ^ 30 * s)).mp e

/-- The density factor is at most the three-fifths power of
the local gas fraction. -/
theorem cold_density (h : s ∈ Icc (0:ℝ) 1) : (s / cold s ^ 2) ^ 5 ≤ s ^ 3 := by
  have k : s / cold s ^ 5 ≤ 1 := cold_bound h
  have p := h.1
  have l := (cold_range h).1
  have e : 0 ≤ s / cold s ^ 5 := by positivity
  calc
    _ = s ^ 3 * (s / cold s ^ 5) ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ e k)


theorem cold_cap {P H : ℝ} (h : s ∈ Icc (0:ℝ) 1) (c : 0 ≤ H) (e : P ≤ H*s) :
    P / cold s ^ 5 ≤ H * ceiling := by
  refine (div_le_div_of_nonneg_right e (pow_nonneg (cold_range h).1.le _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cold_bound h) c

theorem log_slow (h : s ∈ Ioc (0:ℝ) 1) : -Real.log s ≤ 30 * slow s := by
  have t := (slow_range (Ioc_subset_Icc_self h)).1
  rcases le_total s (1/4) with a|a
  · have b : slow s = 1 - 1 / 30 * Real.log s := by
      simp [slow,switch,Real.smoothTransition.zero_of_nonpos (show 4*s-1 ≤ 0 by linarith)]
    linarith
  have b := Real.log_le_log (by norm_num) a
  rw [one_div,Real.log_inv] at b
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
