/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEquation

/-! # Dominated history projections at a weak limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {J : Type} {U : Ultrafilter J} {A : Set X} {μ : J → FiniteMeasure X}
    {ν : FiniteMeasure X} {C : ℝ≥0}
variable {η : J → FiniteMeasure X} {σ : FiniteMeasure X}

/-- Pass a measure inequality to the limit by taking a weak limit of
the nonnegative remainders. The same fixed support and mass bounds
suffice for this additional extraction. -/
theorem weak_le [T2Space X] [NormalSpace X] [SecondCountableTopology X] (k : IsCompact A)
    (h : ∀ᶠ j in (U : Filter J), (μ j).mass ≤ C ∧ ∀ᵐ x ∂(μ j : Measure X), x ∈ A)
    (r : ∀ᶠ j in (U : Filter J), (η j : Measure X) ≤ (μ j : Measure X))
    (l : Tendsto μ (U : Filter J) (𝓝 ν)) (m : Tendsto η (U : Filter J) (𝓝 σ)) :
    (σ : Measure X) ≤ (ν : Measure X) := by
  let δ : J → FiniteMeasure X := fun j => ⟨(μ j : Measure X) - (η j : Measure X),inferInstance⟩
  have s : ∀ᶠ j in (U : Filter J), (δ j).mass ≤ C ∧ ∀ᵐ x ∂(δ j : Measure X), x ∈ A := by
    filter_upwards [h] with j v
    have e : (δ j : Measure X) ≤ (μ j : Measure X) := Measure.sub_le
    exact ⟨(ENNReal.toNNReal_mono (measure_ne_top _ _) (e univ)).trans v.1,
      (Measure.absolutelyContinuous_of_le e).ae_le v.2⟩
  obtain ⟨ρ,w,_⟩ := weak_limit k s
  have a : (fun j => δ j + η j) =ᶠ[(U : Filter J)] μ := by
    filter_upwards [r] with j v
    exact Subtype.ext (Measure.sub_add_cancel_of_le v)
  have e := tendsto_nhds_unique l ((w.add m).congr' a)
  rw [e,FiniteMeasure.toMeasure_add]
  exact Measure.le_add_left le_rfl

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
