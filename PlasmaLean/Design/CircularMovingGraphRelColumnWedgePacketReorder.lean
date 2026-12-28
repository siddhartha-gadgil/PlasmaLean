/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketIntegrable

/-! # Reordering the gradient cost by normal coordinate and momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def reorder (q : Y × Cone.Tangent) : Point := (stack q.2 q.1.1,q.1.2)

theorem reorder_preserves :
    MeasurePreserving reorder (volume.prod volume) (volume.prod volume) := by
  let u : Measure ℝ := volume
  let v : Measure Cone.Tangent := volume
  let w : Measure Space := volume
  have a := measurePreserving_prodAssoc u w v
  have b := (MeasurePreserving.id u).prod (Measure.measurePreserving_swap (μ := w) (ν := v))
  have c := (measurePreserving_prodAssoc u v w).symm _
  have d := cart_preserves.prod (MeasurePreserving.id w)
  exact d.comp (c.comp (b.comp a))

theorem reorder_embedding : MeasurableEmbedding reorder :=
  reorder_preserves.measurable.measurableEmbedding fun p q h => by
    have j := congrArg (fun z : Point => ((z.1 2,z.2),lateral z.1)) h
    simpa only [reorder,stack_axis,lateral_stack] using j

def restrictSlot (K : Set Space) (P : Point → ℝ) (z : Y × Cone.Tangent) :=
  (K ×ˢ univ).indicator P (reorder z)

open Classical in
theorem restrictSlot_value (K : Set Space) (P : Point → ℝ) (y : Y) (x : Cone.Tangent) :
    restrictSlot K P (y,x) =
      if stack x y.1 ∈ K then P (stack x y.1,y.2) else 0 := by
  by_cases h : stack x y.1 ∈ K <;> simp [restrictSlot,indicator,reorder,h]

theorem reorder_integral {K : Set Space} (k : IsCompact K) {P : Point → ℝ}
    (i : Integrable P ((volume.restrict K).prod volume)) :
    Integrable (restrictSlot K P) (volume.prod volume) ∧
    (∫ z, P z ∂(volume.restrict K).prod volume) =
      ∫ y, ∫ x, restrictSlot K P (y,x) := by
  have e : (volume.restrict K).prod (volume : Measure Space) =
      (volume.prod volume).restrict (K ×ˢ univ) := by
    simpa only [Measure.restrict_univ] using
      Measure.prod_restrict (μ := volume) (ν := volume) K (univ : Set Space)
  rw [e] at i ⊢
  have m : MeasurableSet (K ×ˢ (univ : Set Space)) := k.measurableSet.prod MeasurableSet.univ
  have q := (integrable_indicator_iff m).2 i
  have u : Integrable (restrictSlot K P) (volume.prod volume) :=
    reorder_preserves.integrable_comp_of_integrable q
  refine ⟨u,?_⟩
  rw [← integral_indicator m,← reorder_preserves.integral_comp reorder_embedding]
  exact integral_prod _ u

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
