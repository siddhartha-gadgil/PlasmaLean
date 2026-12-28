/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPull

/-! # One-slab conditioning on arbitrary compactly supported phase laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X : Type} [MeasurableSpace X] {A B M : Measure X}
    {P Q : Measure (X × X)} {π : Measure (X × Bool × X)} {T : Tests X} {a : X → ℝ}
variable [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [BorelSpace X]
    [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure M]

theorem Forward.supported (p : Forward T A B M) (q : Closed T a)
    {K : Set X} (c : IsCompact K) (d : K.Nonempty) (b : ∀ x ∈ K, 0 ≤ a x)
    (j : ∀ᵐ x ∂A, x ∈ K) (k : ∀ᵐ x ∂B, x ∈ K) (l : ∀ᵐ x ∂M, x ∈ K) :
    ∃ P Q, Slab T A B M P Q := by
  have := isCompact_iff_compactSpace.mp c
  have := d.to_subtype
  have h {N : Measure X} (w : ∀ᵐ x ∂N, x ∈ K) :
      (N.comap (Subtype.val : K → X)).map Subtype.val = N :=
    (map_comap_subtypeVal c.measurableSet N).trans (Measure.restrict_eq_self_of_ae_mem w)
  have v := p.pullback continuous_subtypeVal measurable_subtypeVal (h j) (h k) (h l)
  obtain ⟨P,Q,u⟩ := v.slab (q.pullback _) (fun x => b _ x.property)
  exact ⟨_,_,p.push_slab measurable_subtypeVal (h j) (h k) (h l) u⟩

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
