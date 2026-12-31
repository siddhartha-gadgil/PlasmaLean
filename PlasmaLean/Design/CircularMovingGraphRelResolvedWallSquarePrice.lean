/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareIntegral

/-! # Explicit coefficient of inverse squared scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {κ d : ℝ} {S : Set Space}

variable {Q : Measure Book} {N F : ℝ}

/-- Force is integrated in square against the occupied phase measure. -/
structure SquareBudget (D : Set Space) (y : SI.System W) (i : Fin 4)
    (N F : ℝ) : Prop where
  entries : (incoming D y i 0 10).real univ ≤ N
  finite : Integrable (fun z => ‖lorentz y i z‖ ^ 2) (occupied D y i 0 10)
  force : (∫ z, ‖lorentz y i z‖ ^ 2 ∂occupied D y i 0 10) ≤ F

/-- Coefficient to multiply by the inverse square of the scattering
parameter. The slack κ is determined by the local creation rate. -/
def squarePrice (i : Fin 4) (P d κ N F : ℝ) :=
  (SI.light / 2) ^ 2 * ((2 * edge P d κ + 10 * timePrice i P d) * N + forcePrice P d * F)

theorem timePrice_nonneg (i : Fin 4) (P : ℝ) (hd : 0 < d) : 0 ≤ timePrice i P d :=
  add_nonneg (valueCost_nonneg i hd) (by positivity)

theorem squarePrice_nonneg (i : Fin 4) (P : ℝ) (hd : 0 < d) (hk : 0 < κ)
    (n : 0 ≤ N) (f : 0 ≤ F) : 0 ≤ squarePrice i P d κ N F := by
  have := edge_nonneg P d hk
  have := timePrice_nonneg i P hd
  unfold squarePrice forcePrice
  positivity

theorem square_price_eq (i : Fin 4) (P d κ N F α : ℝ) :
    2 * (gain α ^ 2 * edge P d κ) * N +
      (10 * N) * (gain α ^ 2 * timePrice i P d) + gain α ^ 2 * forcePrice P d * F =
      squarePrice i P d κ N F / α ^ 2 := by
  unfold squarePrice gain
  ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
