/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthFunded
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalChannels

/-! # A common finite-coil installation supporting the width tests -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

open PhotonCost Withdrawal Distributed

theorem installed (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    Onset.Sensor.SharpSpan v ∧ ∃ u, ∃ J : Gaps (v:=v) u,
    ∀ c ∈ Icc (52000 : ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧
    ∃ ρ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ρ, ∃ M S, ∀ ε > (0 : ℝ),
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10, ∃ δ,
      Range b y (thickening s (faces v)) S δ := by
  obtain ⟨v,j,h,_,_,_,u,J,_,_,_,zones⟩ := realized_channels pt pb
  refine ⟨v,j,h,u,J,?_⟩
  intro c t
  obtain ⟨x,y,q,k,_⟩ := zones c t
  exact ⟨x,y,q,k,funded J x y⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
