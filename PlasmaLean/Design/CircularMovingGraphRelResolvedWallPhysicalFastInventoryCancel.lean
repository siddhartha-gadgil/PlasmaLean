/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningComposite
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedMoment

/-! # Radial moments annihilate the entire angular transient -/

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

/-- Subtract the scalar component after angular evolution. The remaining
modes have zero spherical average even with an arbitrary radial weight. -/
theorem silent {f w : Space → ℝ} (h : Split f) (g : Invariant w) (ν : ℝ → ℝ) (t : ℝ) :
    part .scalar (w * (limitTrace f ν t - part .scalar f)) = 0 := by
  let A := fun p : Space => Real.exp (-(2 * ν ‖p‖) * t)
  let B := fun p : Space => Real.exp (-(6 * ν ‖p‖) * t)
  have a : Invariant A := fun p q u => by simp only [A,u]
  have b : Invariant B := fun p q u => by simp only [B,u]
  have e : limitTrace f ν t - part .scalar f =
      A * part .dipole f + B * (part .diagonal f + part .mixed f) := by
    funext p
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,layer_eq,A,B]
    ring
  rw [e,part_mul g,part_add,part_mul a,part_mul b,part_add,
    (h .dipole).project,(h .diagonal).project,(h .mixed).project]
  simp

theorem silent_integral {f w : Space → ℝ} (h : Split f) (g : Invariant w)
    (ν : ℝ → ℝ) (t : ℝ)
    (i : Integrable (fun p => (limitTrace f ν t p - part .scalar f p) * w p)) :
    (∫ p, (limitTrace f ν t p - part .scalar f p) * w p) = 0 := by
  rw [← scalar_integral i,
    show (fun p => (limitTrace f ν t p - part .scalar f p) * w p) =
      w * (limitTrace f ν t - part .scalar f) from funext fun p => mul_comm _ _,
    silent h g]
  simp

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
