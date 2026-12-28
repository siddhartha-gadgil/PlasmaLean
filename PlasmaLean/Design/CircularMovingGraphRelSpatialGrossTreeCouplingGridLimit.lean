/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSupport
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak compactness of a fixed-support family along a chosen ultrafilter -/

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

/-- A prescribed ultrafilter selects weak limits for all the required
finite-measure families at once. The support bound survives the limit. -/
theorem weak_limit [T2Space X] (k : IsCompact A)
    (h : ∀ᶠ j in (U : Filter J), (μ j).mass ≤ C ∧ ∀ᵐ x ∂(μ j : Measure X), x ∈ A) :
    ∃ ν : FiniteMeasure X, Tendsto μ (U : Filter J) (𝓝 ν) ∧ ∀ᵐ x ∂(ν : Measure X), x ∈ A := by
  have c := isCompact_setOfPred_finiteMeasure_le_of_isCompact C k
  have m : {v : FiniteMeasure X | v.mass ≤ C ∧ v Aᶜ = 0} ∈ Ultrafilter.map μ U := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ j in (U : Filter J), (μ j).mass ≤ C ∧ μ j Aᶜ = 0
    filter_upwards [h] with j e
    exact ⟨e.1,((μ j).null_iff_toMeasure_null _).mpr (ae_iff.mp e.2)⟩
  obtain ⟨ν,q,w⟩ := c.ultrafilter_le_nhds' _ m
  rw [Ultrafilter.coe_map] at w
  exact ⟨ν,w,ae_iff.mpr ((ν.null_iff_toMeasure_null _).mp q.2)⟩

/-- For a previously determined weak limit a tighter eventual compact
support can therefore be imposed separately for each constraint. -/
theorem weak_support [T2Space X] [NormalSpace X] [SecondCountableTopology X] (k : IsCompact A)
    (h : ∀ᶠ j in (U : Filter J), (μ j).mass ≤ C ∧ ∀ᵐ x ∂(μ j : Measure X), x ∈ A)
    (l : Tendsto μ (U : Filter J) (𝓝 ν)) : ∀ᵐ x ∂(ν : Measure X), x ∈ A := by
  obtain ⟨ρ,r,w⟩ := weak_limit k h
  rwa [tendsto_nhds_unique l r]

/-- An eventually fixed continuous projection survives the weak limit. -/
theorem weak_map [T2Space Y] [NormalSpace Y] [SecondCountableTopology Y]
    {g : X → Y} (c : Continuous g) {ρ : Measure Y}
    (h : ∀ᶠ j in (U : Filter J), (μ j : Measure X).map g = ρ)
    (l : Tendsto μ (U : Filter J) (𝓝 ν)) : (ν : Measure X).map g = ρ := by
  obtain ⟨j,hj⟩ := h.exists
  have f : IsFiniteMeasure ρ := by
    rw [← hj]
    infer_instance
  have e : (fun j => (μ j).map g) =ᶠ[(U : Filter J)] fun _ => (⟨ρ,f⟩ : FiniteMeasure Y) := by
    filter_upwards [h] with i hi
    exact Subtype.ext hi
  have v := ((FiniteMeasure.continuous_map c).tendsto ν).comp l
  exact congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique v (tendsto_const_nhds.congr' e.symm))

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
