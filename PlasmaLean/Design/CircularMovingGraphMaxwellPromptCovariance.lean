/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptBound

/-! # Two-time correlations of the Maxwell launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


theorem deficit_even (U : State) (a : ℝ) : deficit U (-a) = deficit U a := by
  rw [deficit,deficit,inner_sub_left,inner_sub_left,MaxwellGroup.pairing (-a),neg_neg,
    Complex.sub_re,Complex.sub_re]
  exact congrArg (_ - ·) (inner_re_symm (𝕜:=ℂ) U (free a U))

theorem deficit_abs (U : State) (a : ℝ) : deficit U |a| = deficit U a := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,deficit_even]

theorem shifted_pair (U : State) (a b : ℝ) :
    (inner ℂ (free a U) (free b U)).re =
      (inner ℂ U U).re - deficit U (a-b) := by
  rw [← (free (-b)).inner_map_map,← group,← group,neg_add_cancel,free_zero,
    show -b+a = a-b by ring,deficit,inner_sub_left,Complex.sub_re]
  ring

theorem electric_pair {U : State} (h : reverse U = -U) (a b : ℝ) :
    (inner ℂ (electric (free a U)) (electric (free b U))).re =
      (deficit U (a+b) - deficit U (a-b))/2 := by
  simp only [electric,reverse_free,h,map_neg,← sub_eq_add_neg,inner_smul_left_eq_smul,
    inner_smul_right_eq_smul,inner_sub_left,inner_sub_right,Complex.smul_re,smul_eq_mul,
    Complex.sub_re,shifted_pair,sub_neg_eq_add]
  rw [show -a-b = -(a+b) by ring,show -a+b = -(a-b) by ring,deficit_even,deficit_even]
  ring

theorem combined_pair (U : State) (a b : ℝ) :
    (inner ℂ (free a U - U) (free b U - U)).re =
      deficit U a + deficit U b - deficit U (a-b) := by
  simp only [inner_sub_left,inner_sub_right,Complex.sub_re,shifted_pair]
  rw [show (inner ℂ U (free b U)).re = (inner ℂ (free b U) U).re from
    inner_re_symm (𝕜:=ℂ) _ _]
  simp only [deficit,inner_sub_left,Complex.sub_re]
  ring

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
