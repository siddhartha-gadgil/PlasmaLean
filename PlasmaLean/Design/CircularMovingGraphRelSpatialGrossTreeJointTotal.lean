/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPrefix

/-! # The pulse count is the mass of all paired histories -/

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
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

variable {F G : Measure Book} {R : Measure Linked}

/-- The first coordinate is the complete event, with its spacetime mark. -/
def stamp (z : Linked) : Mark := z.1.1

theorem stamp_meas : Measurable stamp := measurable_fst.fst

/-- Reading a time and spatial window on the two histories gives the
corresponding marginal of physical draws. -/
theorem Participants.window (j : Participants F G (reactions D y b P a) R)
    {T : Set ℝ} {A : Set Space} (t : MeasurableSet T) (w : MeasurableSet A) :
    R.real (stamp ⁻¹' Joint.window T A) =
      (reactions D y b P a).real (Joint.window T A) := by
  have e : R.map stamp = _ := j.events
  rw [Measure.real,Measure.real,← e,Measure.map_apply stamp_meas (window_meas t w)]

/-- No part of the paired law is outside the observation region or pulse. -/
theorem Participants.total (j : Participants F G (reactions D y b P a) R)
    (g : Operation.Cells P M L a) (h : Thermal y b P a) (d : MeasurableSet D) :
    R.real univ = (reactions D y b P a).real (Joint.window (Ioc 0 10) D) := by
  have e : R.map stamp = _ := j.events
  have f : R univ = (reactions D y b P a) univ := by
    rw [← e,Measure.map_apply stamp_meas MeasurableSet.univ,preimage_univ]
  rw [Measure.real,Measure.real,f,reactions_apply g h D MeasurableSet.univ,
    window_count g h measurableSet_Ioc d Subset.rfl Subset.rfl]
  simp only [preimage_univ,fun t x => local_count (g.packed t (SI.light⁻¹ • x)) b,
    Operation.restore]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
