/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingApproximation

/-! # Simultaneous conditional moment coupling with two prescribed marginals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : Relation X Y} {F : envelope X ν →ₗ[ℝ] ℝ} {π : Measure (X × Y)}

/-- One joint law represents every pair of related tests, against
every bounded Borel test of the starting state. -/
structure Matched (R : Relation X Y) (μ : Measure X) (ν : Measure Y)
    (π : Measure (X × Y)) : Prop where
  finite : IsFiniteMeasure π
  final : π.map Prod.snd = ν
  agrees : ∀ f g, (f,g) ∈ R → ∀ a : X → ℝ, Measurable a → ∀ M : ℝ, (∀ x, ‖a x‖ ≤ M) →
    (∫ z, a z.1 * g z.2 ∂π) = ∫ x, a x * f x ∂μ

theorem Witness.matched (p : Witness R μ ν F π) (w : Ordered R μ ν) :
    Matched R μ ν π := by
  have := p.finite
  refine ⟨p.finite,p.second,?_⟩
  intro f g l a m M b
  obtain ⟨k,h,u⟩ := multiplier_approx (μ + π.map Prod.fst) m b
  obtain ⟨u,v⟩ := ae_add_measure_iff.mp u
  have c : ∀ᵐ z ∂π, Tendsto (fun n => k n z.1) atTop (𝓝 (a z.1)) := by
    exact ae_of_ae_map measurable_fst.aemeasurable v
  have d : Integrable f μ :=
    (w.regular _ _ l).1.integrable_of_hasCompactSupport (.of_compactSpace _)
  have s := multiplier_limit (q:=Prod.fst) measurable_fst (p.pulled (w.regular _ _ l).2).1 h c
  have r := multiplier_limit (q:=id) measurable_id d h u
  have e (n : ℕ) : (∫ z, k n z.1 * g z.2 ∂π) = ∫ x, k n x * f x ∂μ :=
    (p.represent (k n) (w.regular _ _ l).2).symm.trans (p.weighted_value w l (k n))
  exact tendsto_nhds_unique (s.congr' (Eventually.of_forall e)) r

theorem Ordered.couple (p : Ordered R μ ν) : ∃ π, Matched R μ ν π := by
  obtain ⟨_,π,h⟩ := p.witness
  exact ⟨π,h.matched p⟩


theorem Ordered.unit_couple (p : Ordered R μ ν)
    (unit : ((1 : X → ℝ),(1 : Y → ℝ)) ∈ R) :
    ∃ π, Matched R μ ν π ∧ π.map Prod.fst = μ := by
  obtain ⟨_,π,h⟩ := p.witness
  exact ⟨π,h.matched p,h.first p unit⟩

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
