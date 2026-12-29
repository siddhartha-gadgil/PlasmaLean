/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralRecord

/-! # Randomized subdivision of an existing kinetic history -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}


/-- The complete Brownian outcome, with the start and end times of
one of its live subintervals. The original outcome is retained. -/
abbrev Piece := Enlarged × ℝ × ℝ

/-- Time in seconds and a rejection-sampling mark in (0,3]. -/
abbrev Proposal := ℝ × ℝ

abbrev Attempt := Proposal × Piece

def initial (z : Enlarged) : Piece := (z,(entryState z.1).1,(exitState z.1).1)

def earlier (a : Attempt) : Piece := (a.2.1,a.2.2.1,a.1.1)

def later (a : Attempt) : Piece := (a.2.1,a.1.1,a.2.2.2)

def live (t : ℝ) : Set Piece := {r | r.2.1 ≤ t ∧ t ≤ r.2.2}

def valid (r : Piece) := (entryState r.1.1).1 ≤ r.2.1 ∧
    r.2.1 < r.2.2 ∧ r.2.2 ≤ (exitState r.1.1).1

def atTime (t : ℝ) (z : Piece) := travel z.1.1 t

def launch (r : Piece) := travel r.1.1 r.2.1

def finish (r : Piece) := travel r.1.1 r.2.2

def crossing (a : Attempt) := atTime a.1.1 a.2

theorem initial_meas : Measurable initial :=
  measurable_id.prodMk (((entry_meas.comp measurable_fst).fst).prodMk
    (exit_meas.comp measurable_fst).fst)

theorem earlier_meas : Measurable earlier := by unfold earlier; fun_prop

theorem later_meas : Measurable later := by unfold later; fun_prop

theorem live_meas (t : ℝ) : MeasurableSet (live t) :=
  (measurableSet_le measurable_snd.fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd.snd)

theorem atTime_meas (t : ℝ) : Measurable (atTime t) :=
  recovered_meas.comp (measurable_fst.fst.prodMk measurable_const)

theorem launch_meas : Measurable launch :=
  recovered_meas.comp (measurable_fst.fst.prodMk measurable_snd.fst)

theorem finish_meas : Measurable finish :=
  recovered_meas.comp (measurable_fst.fst.prodMk measurable_snd.snd)

theorem crossing_meas : Measurable crossing :=
  recovered_meas.comp (measurable_snd.fst.fst.prodMk measurable_fst.fst)

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
