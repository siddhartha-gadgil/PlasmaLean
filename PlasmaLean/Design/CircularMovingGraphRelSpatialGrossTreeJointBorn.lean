/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSink

/-! # Birth law of both products and total rate of a collision -/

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

/-- Gross fast helium birth. Slowing out of this slot has been restored. -/
def birthA (b : Calibrated) (P : Parameters) (u : Mild.Cell) :=
  momentum (fun v => 10^20 * (rawLaw b P u (4,v) + slowdown b u v))

/-- Neutron birth in the kinetic source. -/
def birthN (b : Calibrated) (P : Parameters) (u : Mild.Cell) :=
  momentum (fun v => 10^20 * rawLaw b P u (5,v))

/-- The two products are taken from precisely the same draw. -/
theorem local_products (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    (localDraw b P u).map (Function.uncurry Local.alpha) = birthA b P u ∧
    (localDraw b P u).map (Function.uncurry Local.neutron) = birthN b P u := by
  rw [outlet_map Reaction.outlet_alpha h,outlet_map Reaction.outlet_neutron h]
  constructor
  · apply withDensity_congr_ae
    filter_upwards [slots h b] with v e using congrArg ENNReal.ofReal e.2.2.1.symm
  · apply withDensity_congr_ae
    filter_upwards [slots h b] with v e using congrArg ENNReal.ofReal e.2.2.2.symm

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
