/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryEvent

/-! # Fuel credit and an upper envelope for fast-helium power -/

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

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

variable {P : Parameters} {U : Cell} {B : ℝ}

/-- The birth-energy ceiling is an event average and is lower than a
pointwise bound on the energy of an individual outgoing ion. -/
theorem price (a : Calibrated) (p : Packed P B L U) :
    Operation.produced a P U ≤ 3900 * Operation.events a P U := by
  have j := (moment_bounds P U).2.1.2
  have g := (((Operation.witness p.nonneg L).theta a).bound 0 U).1
  rw [(Operation.cover p).gate] at g
  have s := mul_le_mul_of_nonneg_left j g
  rw [birthK,score_raw P _ p.fuel,← score_one P U,score_raw P _ p.fuel] at s
  rw [Operation.produced,Operation.events]
  linarith only [s]

theorem produced_le (a : Calibrated) (p : Packed P B L U) (q : P.q = 0.01) :
    Operation.produced a P U ≤ 2636.4 := by
  linarith only [price a p,event_le a p q]

theorem residual_le (a : Calibrated) (p : Packed P B L U) (q : P.q = 0.01) :
    Operation.produced a P U - 3500 * Operation.events a P U ≤ 270.4 := by
  linarith only [price a p,event_le a p q]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
