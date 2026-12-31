/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronFuel

/-! # The five charged slots determine all feedback coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

namespace Fast
open RelFiber
open Kernel.Local
namespace SameGas
variable {u v : Cell} (h : SameGas u v)
include h

variable (w : Transfer.Window) (b : Calibrated) (P : Parameters)

theorem number {i : Fin 6} (j : i ≠ 5) : w.number i u = w.number i v := by
  unfold Window.number
  apply integral_congr_ae
  filter_upwards [h.single w.M j] with x hx
  rw [hx]

theorem weighted {i : Fin 6} (j : i ≠ 5) (φ : Space → ℝ) :
    w.weighted i φ u = w.weighted i φ v := by
  unfold Window.weighted
  apply integral_congr_ae
  filter_upwards [h.single w.M j] with x hx
  rw [hx]

theorem floor (e : ℝ) : w.eStar e u = w.eStar e v := by
  rw [Window.eStar,Window.eStar,h.number w (by norm_num : (2:Fin 6) ≠ 5)]

theorem mean (e : ℝ) : w.mean b e u = w.mean b e v := by
  have a : w.kinetic u = w.kinetic v :=
    h.weighted w (by norm_num : (2:Fin 6) ≠ 5) _
  rw [Window.mean, Window.mean, h.floor w e, a]

theorem gate (t : ℝ) : (w.gate b).value t u = (w.gate b).value t v := by
  rw [Window.gate_eq, Window.gate_eq,Window.gateRaw,Window.gateRaw]
  simp only [Window.charged, h.mean w b, h.number w (by norm_num : (0:Fin 6) ≠ 5),
    h.number w (by norm_num : (1:Fin 6) ≠ 5), h.number w (by norm_num : (2:Fin 6) ≠ 5),
    h.number w (by norm_num : (3:Fin 6) ≠ 5), h.number w (by norm_num : (4:Fin 6) ≠ 5)]

theorem radiation : w.lossRad b u = w.lossRad b v := by
  simp only [Window.lossRad, Window.ions, h.mean w b, h.number w (by norm_num : (0:Fin 6) ≠ 5),
    h.number w (by norm_num : (1:Fin 6) ≠ 5), h.number w (by norm_num : (2:Fin 6) ≠ 5),
    h.number w (by norm_num : (3:Fin 6) ≠ 5), h.number w (by norm_num : (4:Fin 6) ≠ 5)]

theorem deposit : w.De u = w.De v := by
  simp only [Window.De, Window.Ptr, Window.J, Window.fastK,
    h.number w (by norm_num : (4:Fin 6) ≠ 5), h.weighted w (by norm_num : (4:Fin 6) ≠ 5)]

theorem controller : w.Pc b P u = w.Pc b P v := by
  simp only [Window.Pc, h.deposit w, Window.GU, Window.PU, Window.J, Window.fastU,
    h.number w (by norm_num : (4:Fin 6) ≠ 5), h.weighted w (by norm_num : (4:Fin 6) ≠ 5),
    lossU, birthU, h.score_eq P]

end SameGas
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
