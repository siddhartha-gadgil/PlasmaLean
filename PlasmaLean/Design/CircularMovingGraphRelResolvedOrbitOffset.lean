/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitFloor

/-! # Numerical gyro offsets for the protected plasma populations -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

/-- Distances in metres for a one-tesla floor. -/
def gyroOffset : PulseSpecies → ℝ
  | .deuterium => 0.183
  | .tritium => 0.225
  | .electron => 0.00127

theorem offset_pos (j : PulseSpecies) : 0 < gyroOffset j := by
  cases j <;> norm_num [gyroOffset]

theorem offset_check (j : PulseSpecies) :
    momentumRadius j/|Collar.coupling (position j)| * (2*1.001) < gyroOffset j := by
  cases j <;> norm_num [momentumRadius,Collar.coupling,position,SI.charge,SI.light,
    Fusion.keV,gyroOffset]

theorem offset_fits {H : ℝ} (h : 0 < H) (a : k.A = 1.001 / H) (j : PulseSpecies) :
    k.span (position j) (momentumRadius j) < gyroOffset j / H := by
  unfold Collar.span
  rw [a,← mul_div_assoc,← mul_div_assoc]
  exact div_lt_div_of_pos_right (offset_check j) h

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
