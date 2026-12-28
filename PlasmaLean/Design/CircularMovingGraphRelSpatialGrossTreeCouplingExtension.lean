/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPositive

/-! # Positive extension to a singly dominated test space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {R : Relation X Y}
variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

structure Assigned (R : Relation X Y) (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    (F : envelope X ν →ₗ[ℝ] ℝ) : Prop where
  positive : ∀ v, 0 ≤ v → 0 ≤ F v
  agrees : ∀ v r, (v,r) ∈ quotes R μ ν → F v = r

theorem Ordered.assign (p : Ordered R μ ν) :
    ∃ F, Assigned R μ ν F := by
  let e := fieldMap R μ ν
  obtain ⟨l,k,g⟩ := Clock.factor (U:=↥(quotes R μ ν)) (V:=↥(envelope X ν))
    e (priceMap R μ ν) (fun u h => p.positive u h)
  have d (v : envelope X ν) : ∃ x : LinearMap.range e, 0 ≤ x.val + v := by
    obtain ⟨b,w,h⟩ := v.property
    let q : quotes R μ ν := ⟨_,fee_quoted R μ w⟩
    refine ⟨e.rangeRestrict q,?_⟩
    intro z
    change 0 ≤ b z.2 + v.val z
    exact neg_le_iff_add_nonneg.mp (neg_le_abs _ |>.trans (h z))
  let : PosSMulMono ℝ ↥(envelope X ν) := by
    constructor
    intro c hc v w h z
    exact mul_le_mul_of_nonneg_left (h z) hc
  obtain ⟨F,a,b⟩ := riesz_extension (PointedCone.positive ℝ (envelope X ν)) ⟨e.range,l⟩ g d
  refine ⟨F,b,?_⟩
  intro v r z
  let u : quotes R μ ν := ⟨(v,r),z⟩
  exact (a (e.rangeRestrict u)).trans (k u)

variable {F : envelope X ν →ₗ[ℝ] ℝ}

theorem Assigned.fixed (p : Assigned R μ ν F) {b : Y → ℝ} (k : Integrable b ν) :
    F (fee X b k) = ∫ y, b y ∂ν := p.agrees _ _ (fee_quoted R μ k)

theorem Assigned.mono (p : Assigned R μ ν F) {v w : envelope X ν} (h : v ≤ w) :
    F v ≤ F w := by
  have k := p.positive (w-v) (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at k

theorem Assigned.control (p : Assigned R μ ν F) {v : envelope X ν} {b : Y → ℝ}
    (k : Integrable b ν) (h : ∀ z, |v.val z| ≤ b z.2) :
    |F v| ≤ ∫ y, b y ∂ν := by
  rw [abs_le,← p.fixed k,← map_neg]
  exact ⟨p.mono (fun z => (abs_le.mp (h z)).1), p.mono (fun z => (abs_le.mp (h z)).2)⟩

theorem Assigned.weighted_value (p : Assigned R μ ν F)
    (w : Ordered R μ ν) {f : X → ℝ} {g : Y → ℝ} (h : (f,g) ∈ R) (a : C(X,ℝ)) :
    F (weighted a g (w.regular _ _ h).2) = ∫ x, a x * f x ∂μ :=
  p.agrees _ _ (w.weighted_quoted h a)

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
