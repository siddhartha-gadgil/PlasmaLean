/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointIncident

/-! # Joint measurability of the actual two-body reaction density -/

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

/-- The SI reaction gate on the actual cell family. -/
theorem gate_meas (g : Operation.Cells P M L a) (b : Calibrated) :
    Measurable (fun z : ℝ × Space => strength b (a z.1 (SI.light⁻¹ • z.2))) := by
  let s := Operation.witness g.nonneg L
  have c : Continuous (fun u => (s.theta b).value 0 u) :=
    (s.theta b).joint.comp (continuous_const.prodMk continuous_id)
  have e : (fun z : ℝ × Space => (s.theta b).value 0 (a z.1 (SI.light⁻¹ • z.2))) =
      fun z => rawGate b (a z.1 (SI.light⁻¹ • z.2)) :=
    funext fun z => (Operation.cover (g.si.packed z.1 z.2)).gate b 0
  unfold strength
  rw [show (fun z : ℝ × Space => 10^20 * rawGate b (a z.1 (SI.light⁻¹ • z.2))) =
      fun z => 10^20 * (s.theta b).value 0 (a z.1 (SI.light⁻¹ • z.2)) from
      funext fun z => congrArg ((10:ℝ)^20 * ·) (congrFun e z).symm]
  exact measurable_const.mul (c.comp_stronglyMeasurable g.si.meas).measurable

/-- The full mark density with both incoming velocities, the laboratory
clock and the physical spatial variable. -/
def intensity (y : SI.System W) (b : Calibrated) (P : Parameters)
    (a : ℝ → Space → Mild.Cell) (z : Mark) :=
  strength b (a z.1 (SI.light⁻¹ • z.2.1)) *
    pairDensity (scaledRate P.c P.q) (fun p => incident y 0 (z.1,z.2.1,p))
      (fun p => incident y 1 (z.1,z.2.1,p)) z.2.2.1

/-- Joint measurability permits integration over arbitrary measurable
subsets of time, position and reaction marks. -/
theorem intensity_meas (g : Operation.Cells P M L a) (b : Calibrated) (y : SI.System W) :
    Measurable (intensity y b P a) := by
  exact ((gate_meas g b).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (((scaledRate_bound P.hc P.q).meas.comp measurable_snd.snd.fst).mul
      (((incident_meas y 0).comp (show Measurable phaseD by unfold phaseD; fun_prop)).mul
       ((incident_meas y 1).comp (show Measurable phaseT by unfold phaseT; fun_prop))))

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
