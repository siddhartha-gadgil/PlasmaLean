/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinAdjacent

/-! # Finite gluing of strictly forward segments with common endpoint excess -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

/-- A measure on nonempty finite histories. Visits count every entry
with multiplicity, so their measure fixes all segment observables. -/
structure Joined (μ : Measure Y) (s e : Y → Z) (α β : Measure Z)
    (P : Measure (Trail Z Y)) : Prop where
  finite : IsFiniteMeasure P
  starts : P.map origin = α
  ends : P.fst = β
  positive : ∀ᵐ h ∂P, 0 < length h
  linked : ∀ᵐ h ∂P, Linked s e h
  intensity : visits P = μ

/-- Any strictly forward finite segment law on a standard Borel space
can be rejoined along a common measure on its two endpoint projections.
The time coordinate needs no positive lower bound on durations. -/
theorem glue [Nonempty Y] [StandardBorelSpace Y] [MeasurableEq Z] [IsFiniteMeasure μ]
    (a : Measurable s) (b : Measurable e) (l : μ.map s = α + χ) (r : μ.map e = β + χ)
    {T : Z → ℝ} (t : Measurable T) (k : ∀ᵐ y ∂μ, T (s y) < T (e y)) :
    ∃ P, Joined μ s e α β P := by
  obtain ⟨K,Q,m,p⟩ := process a b l r t k (Classical.arbitrary Y)
  let := p.finite
  exact ⟨done e K Q,inferInstance,p.first,p.last,p.positive,p.linked,p.visits⟩

theorem Joined.occurs (j : Joined μ s e α β P) {R : Y → Prop} (k : ∀ᵐ y ∂μ, R y) :
    ∀ᵐ h ∂P, ∀ n < length h, R (entry h n) := by
  rw [← j.intensity,visits,Measure.ae_sum_iff] at k
  apply ae_all_iff.mpr
  intro n
  exact (ae_restrict_iff' (available_meas n)).mp
    (ae_of_ae_map (entry_meas n).aemeasurable (k n))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
