/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceZero
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipZero

/-! # Spatial vanishing for every matching comparison cell -/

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

theorem value_vacant (d : Loaded b W S w Λ) {Z : Pulse.Exterior.Profile} {U : ℝ → Cell}
    (r : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Z U)
    {z : Space} (i : ∀ y, value Z 0 y = radialSeed x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ))) (z,y))
    (p : Λ*b.R < ‖z‖) {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) (y : Species.Momentum) :
    value Z t y = 0 := by
  have a := flow_zero r (fun w => (i w).trans (seed_zero d p w)) h
  have u := (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp a.1
  have j : (fun p' => Z y.1 (t,p')) =ᵐ[volume] (fun _ => (0:ℝ)) := species_ae u y.1
  have c : Continuous (fun p' => Z y.1 (t,p')) :=
    (r.smooth y.1).continuous.comp (continuous_const.prodMk continuous_id)
  exact congrFun (Measure.eq_of_ae_eq j c continuous_const) y.2

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
