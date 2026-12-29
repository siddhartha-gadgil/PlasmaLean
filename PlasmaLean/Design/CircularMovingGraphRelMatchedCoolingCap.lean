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

def ceiling := Real.exp 1 * (Nat.factorial 30 : ℝ)

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem cold_bound (h : s ∈ Icc (0:ℝ) 1) :
    s / cold s ^ 5 ≤ ceiling := by
  rcases h.1.eq_or_lt with e|p
  · rw [← e,zero_div]
    exact ceiling_pos.le
  have r := slow_range h
  have a := Real.pow_div_factorial_le_exp (1 - Real.log s)
    ((zero_le_one.trans r.1).trans r.2) 30
  rw [Real.exp_sub,Real.exp_log p] at a
  have t := (div_le_div_iff₀ (by positivity) p).mp a
  rw [cold,← pow_mul, inv_pow,div_inv_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans r.1) r.2 30) p.le).trans t

theorem cold_cap {P H : ℝ} (h : s ∈ Icc (0:ℝ) 1) (c : 0 ≤ H) (e : P ≤ H*s) :
    P / cold s ^ 5 ≤ H * ceiling := by
  refine (div_le_div_of_nonneg_right e (pow_nonneg (cold_range h).1.le _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cold_bound h) c

theorem log_slow (h : s ∈ Ioc (0:ℝ) 1) : -Real.log s ≤ 4 * slow s := by
  have t := (slow_range (Ioc_subset_Icc_self h)).1
  rcases le_total s (1/4) with a|a
  · have b : slow s = 1 - Real.log s := by
      simp [slow,switch,Real.smoothTransition.zero_of_nonpos (show 4*s-1 ≤ 0 by linarith)]
    linarith
  have b := Real.log_le_log (by norm_num) a
  rw [one_div,Real.log_inv] at b
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
