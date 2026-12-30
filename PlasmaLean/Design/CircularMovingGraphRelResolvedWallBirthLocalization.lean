/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthGap

/-! # Gradient and Hessian costs only in the two compact strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


structure Localized (χ : Space → ℝ) (S : Set Space) (d : ℝ) : Prop where
  grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ firstPrice/d
  hess : ∀ x, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ secondPrice/d^2
  grad_zero : ∀ x ∉ S, fderiv ℝ χ x = 0
  hess_zero : ∀ x ∉ S, fderiv ℝ (fderiv ℝ χ) x = 0

variable {d : ℝ} {χ : Space → ℝ} {B : Set Space}

theorem localized_at (k : IsCompact K) (p : 0 < d) (w : ℝ) :
    Localized (barrierAt K (d/8) w) (strip K (d/8) w) d := by
  have a : 0 < d/8 := by positivity
  refine ⟨fun x => (scale_grad k a w x).trans_eq ?_,
    fun x => (scale_hess k a w x).trans_eq ?_,fun _ h => strip_grad a h,
    fun _ h => strip_hess a h⟩
  · unfold firstPrice
    field_simp
  · unfold secondPrice
    field_simp
    norm_num

theorem localized (k : IsCompact K) (p : 0 < d) :
    Localized (innerCut K d) (innerStrip K d) d ∧
    Localized (outerCut K d) (outerStrip K d) d :=
  ⟨localized_at k p _,localized_at k p _⟩

theorem Localized.grad_le (b : Localized χ B d) (x : Space) :
    ‖fderiv ℝ χ x‖ ≤ B.indicator (fun _ => firstPrice/d) x := by
  by_cases h : x ∈ B
  · rw [indicator_of_mem h]
    exact b.grad x
  simp only [indicator_of_notMem h,b.grad_zero x h,norm_zero,le_refl]

theorem Localized.hess_le (b : Localized χ B d) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ B.indicator (fun _ => secondPrice/d^2) x := by
  by_cases h : x ∈ B
  · rw [indicator_of_mem h]
    exact b.hess x
  rw [indicator_of_notMem h,b.hess_zero x h]
  exact (@norm_zero (Space →L[ℝ] Space →L[ℝ] ℝ) _).le

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
