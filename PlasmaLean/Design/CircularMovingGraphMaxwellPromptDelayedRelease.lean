/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptMixture

/-! # Linear release response for all distributions of ages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


/-- The uniform estimate includes the square of the total fraction
released. It applies even if this fraction tends to zero. -/
theorem mixture_energy {Ω : Type*} [MeasurableSpace Ω] {U : State} {D : ℝ}
    (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (a : Ω → ℝ),
      Measurable a → (∀ x, a x ∈ Icc 0 t) →
      |‖electric (mixture U μ a)‖ ^ 2 - D * shared μ a| ≤ ε*t * μ.real univ ^ 2 ∧
      |‖induction (mixture U μ a)‖ ^ 2 - D * shared μ a| ≤ ε*t * μ.real univ ^ 2 := by
  filter_upwards [self_mem_nhdsWithin,delayed_window h d (show 0 < ε/4 by positivity)]
    with t pt r μ _ a m b
  have e : |‖electric (mixture U μ a)‖ ^ 2 - D * shared μ a| ≤
      ε/4*t * μ.real univ ^ 2 := by
    rw [electric_mixture h m,shared,← integral_const_mul]
    refine energy_error (electric_int (delayed_int U m)).1 ((shared_int m b).const_mul D) ?_
    exact Eventually.of_forall fun z => (r _ (b z.1) _ (b z.2)).1
  have i : |‖mixture U μ a‖ ^ 2 - 2*D * shared μ a| ≤
      3*(ε/4)*t * μ.real univ ^ 2 := by
    rw [mixture,shared,← integral_const_mul]
    refine energy_error ((delayed_int U m).sub (integrable_const U))
      ((shared_int m b).const_mul (2*D)) ?_
    exact Eventually.of_forall fun z => (r _ (b z.1) _ (b z.2)).2
  rw [← partition] at i
  have it : 0 < t := pt
  have cp : 0 ≤ ε*t * μ.real univ ^ 2 := by positivity
  rw [abs_le] at i e
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
