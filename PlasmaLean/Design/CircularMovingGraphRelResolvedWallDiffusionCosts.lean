/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthLocalization
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingTransport

/-! # Constants for a barrier at a fixed positive distance -/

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

/-- Cost at one endpoint before multiplication by c/(2α). -/
def endpoint (P d : ℝ) := (2 * P) ^ 3 * (firstPrice / d)

/-- Streaming cost per second of occupation in the derivative strip. -/
def streaming (P d : ℝ) := P ^ 3 * SI.light * (secondPrice / d ^ 2)

/-- Cost per unit of Lorentz acceleration integrated against occupation. -/
def forcing (P d : ℝ) := 5 * P ^ 2 * (firstPrice / d)

variable {d : ℝ}

theorem first_nonneg (hd : 0 < d) : 0 ≤ firstPrice / d :=
  div_nonneg (mul_nonneg (by norm_num) kernel₁_nonneg) hd.le

theorem second_nonneg (d : ℝ) : 0 ≤ secondPrice / d ^ 2 :=
  div_nonneg (mul_nonneg (by norm_num) kernel₂_nonneg) (sq_nonneg d)

theorem endpoint_nonneg (hp : 0 < P) (hd : 0 < d) : 0 ≤ endpoint P d :=
  mul_nonneg (by positivity) (first_nonneg hd)

theorem streaming_nonneg (hp : 0 < P) (d : ℝ) : 0 ≤ streaming P d :=
  mul_nonneg (mul_nonneg (by positivity) light_pos.le) (second_nonneg d)

theorem forcing_nonneg (P : ℝ) (hd : 0 < d) : 0 ≤ forcing P d :=
  mul_nonneg (by positivity) (first_nonneg hd)

/-- The coefficients are needed only at positive momenta. No value of
the scattering frequency at the isolated point zero affects a path. -/
def Rate (y : SI.System W) (i : Fin 4) (α : ℝ) : Prop :=
  ∀ p : Space, p ≠ 0 → y.ν i ‖p‖ = α / ‖p‖ ^ 3

/-- The occupied measure has a common support bound, even when the test
chamber of a chosen representative is larger. -/
def Support (D : Set Space) (y : SI.System W) (i : Fin 4) (P : ℝ) : Prop :=
  ∀ᵐ z ∂occupied D y i 0 10, ‖z.2.2‖ ≤ P

theorem difference (y : SI.System W) (i : Fin 4) {S : Set Space}
    (g : Localized χ S d) (hr : 0 < r) (ha : 0 < α) (hp : 0 < P)
    (z : Kinetic.State) :
    |(corrected y i χ α r P).1 z - χ z.2.1| ≤ gain α * endpoint P d := by
  refine (value_bound y i χ hr ha hp z).trans ?_
  unfold endpoint
  have := gain_pos ha
  gcongr
  exact g.grad _

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
