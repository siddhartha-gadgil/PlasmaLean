/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinOrder

/-! # Every segment is visited by the renewal process -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable [IsMarkovKernel K]

variable [IsFiniteMeasure α] [IsFiniteMeasure χ]

omit [IsMarkovKernel K] [IsFiniteMeasure α] [IsFiniteMeasure χ] in
theorem Stage.advance (a : Stage μ s e α β χ K)
    {T : Z → ℝ} (t : Measurable T)
    (l : ∀ᵐ y ∂μ, T (s y) < T (e y)) :
    ∀ᵐ p ∂(α+χ) ⊗ₘ K, T p.1 < T (e p.2.1) := by
  rw [← a.projects,Measure.fst,Measure.snd] at l
  have m := measurableSet_lt (t.comp a.start) (t.comp a.finish)
  have u := (ae_map_iff (p:=fun y => T (s y) < T (e y))
    measurable_fst.aemeasurable m).mp l
  have v := (ae_map_iff (p:=fun y : Y × Bool => T (s y.1) < T (e y.1))
    measurable_snd.aemeasurable (m.preimage measurable_fst)).mp u
  filter_upwards [v,a.attached] with p hp k
  rw [← k]
  exact hp

theorem Stage.exhaust (a : Stage μ s e α β χ K)
    {T : Z → ℝ} (t : Measurable T)
    (l : ∀ᵐ y ∂μ, T (s y) < T (e y)) :
    Measure.sum (generation e K α) = α+χ := by
  have j := a.total_le
  have : IsFiniteMeasure (Measure.sum (generation e K α)) := isFiniteMeasure_of_le (α+χ) j
  have r := Measure.sub_add_cancel_of_le j
  have p := vanishing a.stationary a.finish t
    (ae_mono (product_mono Measure.sub_le) (a.advance t l))
  rwa [p,zero_add] at r

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
