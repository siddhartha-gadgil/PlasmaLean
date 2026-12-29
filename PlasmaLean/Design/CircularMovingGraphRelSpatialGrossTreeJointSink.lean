/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSlots

/-! # Each reaction marginal is the actual measured sink -/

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

variable (t : ℝ) (x : Space)

def sinkSlice (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) : Measure Space :=
  (PhaseMoment.cap (y.u i).R).withDensity (fun v => ENNReal.ofReal (-(y.u i).S t x v))

/-- The local loss on an observed fuel slot is the uncapped physical loss. -/
theorem sink_eq (h : Thermal y b P a) (i : Fin 4) :
    sinkSlice y i t x = momentum (fun v => -(10^20 * rawLaw b P
      (a t (SI.light⁻¹ • x)) (i.castSucc.castSucc,v))) := by
  unfold sinkSlice PhaseMoment.cap momentum
  rw [← withDensity_indicator measurableSet_ball]
  apply withDensity_congr_ae
  filter_upwards [h.source i t x] with v e
  rw [e]
  by_cases j : v ∈ ball (0 : Space) (y.u i).R
  · rw [indicator_of_mem j,indicator_of_mem j]
  · rw [indicator_of_notMem j,indicator_of_notMem j,neg_zero,ENNReal.ofReal_zero]

/-- One event removes the correct deuterium and tritium populations
at this position and this time, with the full incident momentum laws. -/
theorem local_sinks (h : Thermal y b P a) (g : Operation.Cells P M L a) :
    let m := localDraw b P (a t (SI.light⁻¹ • x))
    m.map (Function.uncurry takeD) = sinkSlice y 0 t x ∧
    m.map (Function.uncurry takeT) = sinkSlice y 1 t x := by
  let c := g.packed t (SI.light⁻¹ • x)
  dsimp only
  rw [outlet_map outlet_D c,outlet_map outlet_T c,sink_eq t x h,sink_eq t x h]
  constructor
  · apply withDensity_congr_ae
    filter_upwards [slots c b] with v e using congrArg ENNReal.ofReal e.1.symm
  · apply withDensity_congr_ae
    filter_upwards [slots c b] with v e using congrArg ENNReal.ofReal e.2.1.symm

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
