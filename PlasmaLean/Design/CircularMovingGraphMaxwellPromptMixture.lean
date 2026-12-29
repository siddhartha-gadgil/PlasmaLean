/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptWindow
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSecondMoment

/-! # Releasing a finite measure of support currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Disturbance obtained by releasing a portion of the original
sheet current, distributed according to its age at observation. -/
def mixture (U : State) (μ : Measure Ω) (a : Ω → ℝ) : State :=
  ∫ x, free (a x) U - U ∂μ

/-- Exposure shared by two independently sampled release times.
The mass need not be one. -/
def shared (μ : Measure Ω) (a : Ω → ℝ) : ℝ :=
  ∫ z, min (a z.1) (a z.2) ∂μ.prod μ

theorem delayed_int (U : State) {a : Ω → ℝ} (m : Measurable a) :
    Integrable (fun x => free (a x) U) μ := by
  refine (integrable_const ‖U‖).mono'
    ((free_cont U).comp_aestronglyMeasurable m.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => le_of_eq ((free (a x)).norm_map U)

theorem shared_int {a : Ω → ℝ} (m : Measurable a) {t : ℝ}
    (b : ∀ x, a x ∈ Icc 0 t) :
    Integrable (fun z => min (a z.1) (a z.2)) (μ.prod μ) := by
  refine (integrable_const t).mono'
    (((m.comp measurable_fst).min (m.comp measurable_snd)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (le_min (b z.1).1 (b z.2).1)]
  exact (min_le_left _ _).trans (b z.1).2

omit [IsFiniteMeasure μ] in
theorem electric_int {V : Ω → State} (i : Integrable V μ) :
    Integrable (fun x => electric (V x)) μ ∧
    electric (∫ x, V x ∂μ) = ∫ x, electric (V x) ∂μ := by
  have b := reverse.integrable_comp i
  refine ⟨(i.add b).smul (1/2:ℝ),?_⟩
  simp only [electric, integral_smul, integral_add i b,reverse.integral_comp_comm i]

theorem electric_mixture {U : State} (h : reverse U = -U)
    {a : Ω → ℝ} (m : Measurable a) :
    electric (mixture U μ a) = ∫ x, electric (free (a x) U) ∂μ := by
  have i : Integrable (fun x => free (a x) U - U) μ := (delayed_int U m).sub (integrable_const U)
  rw [mixture,(electric_int i).2]
  simp only [electric_diff,electric_zero h,sub_zero]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
