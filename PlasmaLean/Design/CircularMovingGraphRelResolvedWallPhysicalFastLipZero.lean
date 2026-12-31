/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialReference

/-! # The radial launch retains the physical support radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Mollifier
open Pulse.Exterior

variable {τ β e K₀ w Λ c L F : ℝ} {v : Device τ β} {u : Traces v}
    {J : Gaps u} {x : Zone v.a c 1} {b : Family J x e K₀ 10} {W : Set Space}
    {S : ℝ → Ray.MatrixField}


theorem seed_zero (d : Loaded b W S w Λ) {z : Space} (p : Λ*b.R < ‖z‖)
    (y : Species.Momentum) :
    radialSeed x e (J.state w Λ (S (w/Λ))) (z,y) = 0 := by
  rw [radialSeed,piece]
  apply part_zero
  intro q _
  by_contra j
  exact p.not_ge (mem_closedBall_zero_iff.mp (b.volume d.length d.thin
    (d.profile.data.support (z,y.1,q) j).1))

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
