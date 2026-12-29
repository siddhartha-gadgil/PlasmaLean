/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointGlue

/-! # Two histories meeting the same reaction mark -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory

variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    {m : Measure X} {r s : Measure Y} {f k : X → A} {g : Y → A}

/-- A single marked event and both complete histories. No independence
of the incident species at earlier times is postulated. -/
theorem join_pair [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq A]
    [IsFiniteMeasure m] [IsFiniteMeasure r] [IsFiniteMeasure s]
    (h : Measurable f) (l : Measurable k) (b : Measurable g)
    (e : m.map f = r.map g) (d : m.map k = s.map g) :
    ∃ q : Measure ((X × Y) × Y), IsFiniteMeasure q ∧ q.map (fun z => z.1.1) = m ∧
      q.map (fun z => z.1.2) = r ∧ q.map Prod.snd = s ∧
      ∀ᵐ z ∂q, f z.1.1 = g z.1.2 ∧ k z.1.1 = g z.2 := by
  obtain ⟨p,i,a,c,y⟩ := join h b e
  have t : p.map (k ∘ Prod.fst) = s.map g := by
    rw [← Measure.map_map l measurable_fst,a,d]
  obtain ⟨q,j,u,v,w⟩ := join (l.comp measurable_fst) b t
  have y' : ∀ᵐ z ∂q.map Prod.fst, f z.1 = g z.2 := by rwa [u]
  refine ⟨q,j,?_,?_,v,(ae_of_ae_map measurable_fst.aemeasurable y').and w⟩
  · change q.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,u,a]
  · change q.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,u,c]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
