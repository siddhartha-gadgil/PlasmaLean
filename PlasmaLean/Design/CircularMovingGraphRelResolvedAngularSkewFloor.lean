/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewAlgebra

/-! # Quantitative separation on the whole unbounded quadrant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Space →L[ℝ] E} {C : Space →L[ℝ] E × E}
variable {e : Space} {w : E × E} {s t r ρ σ : ℝ}



theorem split_blend {s t σ : ℝ} (i : s = (s+t)*σ) (j : t = (s+t)*(1-σ))
    (w : E × E) :
    blend σ ((s+t) • w) = s • w.1 + t • w.2 := by
  rw [blend_smul,blend,smul_add,smul_smul,smul_smul,← i,← j]

/-- This records possible growth in a fixed direction and remains
strictly positive if both angular projections happen to vanish. -/
theorem floor (h : Separated A C) :
    ∃ m > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖C e‖) ≤ ‖A e + (s • (C e).1 + t • (C e).2)‖ := by
  obtain ⟨m,p,q⟩ := minimum h
  refine ⟨m,p,?_⟩
  intro e n s i t j
  obtain ⟨σ,k,u,v⟩ := rate_proportions i j
  have a := add_nonneg i j
  have g := q _ (lift (C:=C) n a k)
  let r := (1+‖(s+t) • C e‖)⁻¹
  change m ≤ ‖r • A e + blend σ (r • ((s+t) • C e))‖ at g
  rw [blend_smul,split_blend u v,← smul_add,norm_smul,
    Real.norm_of_nonneg (compact_scale (norm_nonneg _)).1] at g
  rw [norm_smul,Real.norm_of_nonneg a,inv_mul_eq_div] at g
  exact (le_div_iff₀ (by positivity)).mp g

end Resolved.Onset.Skew

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
