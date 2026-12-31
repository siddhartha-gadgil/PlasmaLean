/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariablePhase
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSample
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOccupation

/-! # Effective support of a measured charged phase -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- The observed momentum is in the physical aperture, even when the SI
representation uses a larger chamber for the source and the weak tests. -/
theorem occupied_support (r : Measurement d) (a : Cuts.Regular D) (i : Fin 4) :
    ∀ᵐ z ∂occupied D r.system i 0 10, ‖z.2.2‖ ≤ L := by
  let A := {z : Gross.Tree.Kinetic.State | L < ‖z.2.2‖}
  have m : MeasurableSet A := measurableSet_lt measurable_const measurable_snd.snd.norm
  suffices occupied D r.system i 0 10 A = 0 by
    simpa only [ae_iff,not_le] using this
  rw [← lintegral_indicator_one m, Renewal.full_occupation a _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards with t
  rw [Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards with x
  refine nonpos_iff_eq_zero.mp ((lintegral_mono' (Magnetic.density_law r i t x) le_rfl).trans ?_)
  rw [Magnetic.ceilingLaw,lintegral_smul_measure]
  have h : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      A.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞) (t,x,p) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact indicator_of_notMem (not_lt_of_ge (mem_closedBall_zero_iff.mp hp)) _
  rw [lintegral_congr_ae h]
  simp

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
