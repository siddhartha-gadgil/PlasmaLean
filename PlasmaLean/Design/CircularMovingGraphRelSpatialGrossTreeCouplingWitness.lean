/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingExtension

/-! # A joint measure representing the extension on continuous functions -/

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

structure Witness (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (F : envelope X ν →ₗ[ℝ] ℝ)
    (π : Measure (X × Y)) : Prop extends Assigned R μ ν F where
  finite : IsFiniteMeasure π
  integral : ∀ f : C(X × Y,ℝ), (∫ z, f z ∂π) = F (lift f)

omit [SecondCountableTopology X] in
theorem Ordered.witness (p : Ordered R μ ν) :
    ∃ F π, Witness R μ ν F π := by
  obtain ⟨F,h⟩ := p.assign
  have k : ∀ f : C(X × Y,ℝ), 0 ≤ f → 0 ≤ (F.comp lift) f :=
    fun f l => h.positive _ (fun z => l z)
  obtain ⟨π,a,b⟩ := (F.comp lift).exists_regular_integral_eq k
  exact ⟨F,π,h,inferInstance,b⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem Witness.second (p : Witness R μ ν F π) : π.map Prod.snd = ν := by
  have := p.finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have m : Integrable f ν := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let k : C(X × Y,ℝ) := ⟨fun z => f z.2, f.continuous.comp continuous_snd⟩
  rw [integral_map (f := ⇑f) measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  exact (p.integral k).trans (p.fixed m)

omit [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] in
theorem Witness.first (p : Witness R μ ν F π) (w : Ordered R μ ν)
    (unit : ((1 : X → ℝ),(1 : Y → ℝ)) ∈ R) :
    π.map Prod.fst = μ := by
  have := p.finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let a : C(X,ℝ) := ⟨f,f.continuous⟩
  let k : C(X × Y,ℝ) := ⟨fun z => a z.1, a.continuous.comp continuous_fst⟩
  have j : lift k = weighted a 1 (w.regular _ _ unit).2 := by
    apply Subtype.ext
    funext z
    exact (mul_one _).symm
  rw [integral_map (f := ⇑f) measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  refine (p.integral k).trans ?_
  rw [j,p.weighted_value w unit]
  simp only [Pi.one_apply,mul_one]
  rfl

omit [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
  [BorelSpace Y] in
theorem Witness.tensor (p : Witness R μ ν F π) (a : C(X,ℝ))
    {g : Y → ℝ} (c : Continuous g) (k : Integrable g ν) :
    F (weighted a g k) = ∫ z, a z.1 * g z.2 ∂π := by
  let f : C(X × Y,ℝ) := ⟨fun z => a z.1 * g z.2,
    (a.continuous.comp continuous_fst).mul (c.comp continuous_snd)⟩
  exact (p.integral f).symm

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
