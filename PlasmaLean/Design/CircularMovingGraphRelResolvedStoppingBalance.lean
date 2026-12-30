/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthIntegral

/-! # Conservative births and removals cancel in the inactive phases -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

/-- On a conservative species the same inactive mass belongs to each
augmented snapshot as to the initial augmented incoming law. The positive
source on [0,t] cancels the removal part exactly, without an estimate. -/
theorem cancel (d : Regular D) (c : Continuous χ) (b : WallBirth.Balance y)
    (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂incoming D y 2 0 10) =
      (∫ z, χ z.2.1 ∂sample D y 2 0) + ∫ z, χ z.2.1 ∂passive D y 2 t t := by
  have := incoming_finite d y 2 0 10
  have := snapshot_finite d y 2 t
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have a := compact_int (compact d y 2 0 10)
    (incoming_inside d y 2 (by norm_num : (0:ℝ) ≤ 10)) g
  have j := compact_int (compact d y 2 0 10) (snapshot_inside d y 2 l) g
  rw [incoming,weight_cut d y 2 (signed y 2) l.1 l.2] at a ⊢
  rw [Kinetic.snapshot,passive] at j
  obtain ⟨v,w⟩ := integrable_add_measure.mp a
  obtain ⟨e,f⟩ := integrable_add_measure.mp w
  obtain ⟨r,s⟩ := integrable_add_measure.mp (integrable_add_measure.mp j).2
  have q := b.integral d 0 t (G := fun x => χ x.2) (c.measurable.comp measurable_snd)
  rw [integral_add_measure v w, integral_add_measure e f,passive,integral_add_measure r s,q,
    add_comm (∫ z, χ z.2.1 ∂weight (box D y 2 0 t) (-signed y 2))]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
