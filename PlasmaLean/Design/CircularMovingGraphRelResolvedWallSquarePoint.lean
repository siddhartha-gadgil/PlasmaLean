/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareDrift

/-! # The cost of the drift is quadratic in inverse scattering -/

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

/-- Choosing the regularization radius equal to the square of the
gain avoids an extra limiting argument in the stopped inequality. -/
def trial (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (κ α P : ℝ) :=
  corrected y i (liftCut κ χ) α (gain α ^ 2) P

theorem trial_mem (y : SI.System W) (i : Fin 4)
    (s : ContDiff ℝ ∞ χ) (κ : ℝ) (ha : 0 < α) (P : ℝ) :
    trial y i χ κ α P ∈ tests y i :=
  corrected_mem y i (lift_smooth s κ) α (pow_pos (gain_pos ha) _) _

def timePrice (i : Fin 4) (P d : ℝ) :=
  valueCost i d + 20 * spatialCost P d ^ 2

def forcePrice (P d : ℝ) := 20 * forceCost P d ^ 2

theorem drift_square (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hd : 0 < d)
    (k : κ ∈ Icc (0 : ℝ) 1) (e : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    |(trial y i χ κ α P).2.1 z| ≤
      χ z.2.1 ^ 4 / 40 + gain α ^ 2 * timePrice i P d +
        gain α ^ 2 * forcePrice P d * ‖lorentz y i z‖ ^ 2 := by
  refine (drift_lift s g hd k e a (pow_pos (gain_pos ha) 2) ha hp z h).trans ?_
  unfold timePrice forcePrice
  generalize χ z.2.1 = x
  generalize gain α = u
  generalize spatialCost P d = v
  generalize forceCost P d = b
  generalize ‖lorentz y i z‖ = w
  linarith only [sq_nonneg (x ^ 2 - 20 * u * (v + b * w)), sq_nonneg (u * (v - b * w))]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
