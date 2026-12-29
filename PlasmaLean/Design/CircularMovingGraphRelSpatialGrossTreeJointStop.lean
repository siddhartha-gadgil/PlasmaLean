/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointExit

/-! # The reaction subpopulation on the full Brownian extension -/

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

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {B : Fin 3 → I → Enlarged → ℝ}

/-- The full Brownian history of a participant, including independent
auxiliary Wiener coordinates. -/
def terminated (P : Measure Book) :=
  (enlargedLaw P).restrict {z | (exitState z.1).1 < 10}

/-- The weight for consumed particles is the negative part of the
measured phase source. -/
def removed (D : Set Space) (y : SI.System W) (i : Fin 4) :=
  weight (box D y i 0 10) (-signed y i)

/-- Projection from the enlarged space retains the exact subpopulation. -/
theorem terminated_fst (p : WeakSDE D y i P B) :
    (terminated P).map Prod.fst = lost P := by
  let A := {z : Book | (exitState z).1 < 10}
  have m : MeasurableSet A := measurableSet_lt exit_meas.fst measurable_const
  change ((enlargedLaw P).restrict (Prod.fst ⁻¹' A)).map Prod.fst = _
  rw [← Measure.restrict_map measurable_fst m,p.projection]
  rfl

/-- The terminal projection of consumed histories equals the measured
negative source at all positions, times and momenta. -/
theorem terminated_exit (d : Regular D) (p : WeakSDE D y i P B) :
    (terminated P).map (exitState ∘ Prod.fst) = removed D y i := by
  rw [← Measure.map_map exit_meas measurable_fst,terminated_fst p]
  exact lost_exit d p.toProcess

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
