/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalCount

/-! # Exact time-zero cells for the fixed launch -/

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

namespace Loaded
open LocalEnergy
variable (d : Loaded b W S w Λ) {r : d.Evolution L hi α} {U : ℝ → Space → Cell}

def origin (a : Space) : Cell := seedCell (d.profile.data.seed a)

theorem origin_ae (a : Space) :
    ⇑(d.origin a) =ᵐ[Species.μ] fun y =>
      launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (a,y) := by
  exact (seedCell_ae (d.profile.data.seed a)).trans
    (Eventually.of_forall fun p => congrFun (d.profile.data.prepared a).profile p)

theorem origin_at_zero (g : r.Traced U) : d.origin =ᵐ[volume] U 0 := by
  filter_upwards [Every.launch_eq g,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with a h k r
  rw [h]
  apply Lp.ext
  exact (d.origin_ae a).trans ((EventuallyEq.symm r).trans k.symm)

end Loaded

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
