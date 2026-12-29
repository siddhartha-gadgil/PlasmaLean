/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointIntegrate

/-! # All four projections of the actual spacetime event law -/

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

/-- Time and position are retained when any of the four momenta is selected. -/
def read (out : Reaction.Outcome) (z : Mark) : State :=
  (z.1,z.2.1,out z.2.2.1 z.2.2.2)

theorem read_meas {out : Reaction.Outcome} (o : Outlet out) : Measurable (read out) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (o.cont.measurable.comp measurable_snd.snd))

/-- Arbitrary measurable subsets may depend jointly on time, position,
and the selected momentum. -/
theorem projected {out : Reaction.Outcome} (o : Outlet out)
    (g : Operation.Cells P M L a) (h : Thermal y b P a) (D : Set Space)
    {T : Set State} (s : MeasurableSet T) :
    (reactions D y b P a).map (read out) T =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
        ((localDraw b P (a t (SI.light⁻¹ • x))).map (Function.uncurry out))
          ((fun z => (t,x,z)) ⁻¹' T) := by
  rw [Measure.map_apply (read_meas o) s,reactions_apply g h D ((read_meas o) s)]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  have e : Measurable (fun z : Space => (t,x,z)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply o.cont.measurable (e s)]
  rfl

/-- No fuel history disappears by an unrecorded mechanism. -/
theorem fuel_maps (g : Operation.Cells P M L a) (h : Thermal y b P a) (D : Set Space) :
    (reactions D y b P a).map phaseD = removed D y 0 ∧
    (reactions D y b P a).map phaseT = removed D y 1 := by
  constructor
  · ext T s
    change (reactions D y b P a).map (read takeD) T = _
    rw [projected outlet_D g h D s,removed_apply D y 0 s]
    simp_rw [fun t x => (local_sinks t x h g).1]
  · ext T s
    change (reactions D y b P a).map (read takeT) T = _
    rw [projected outlet_T g h D s,removed_apply D y 1 s]
    simp_rw [fun t x => (local_sinks t x h g).2]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
