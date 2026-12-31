/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareEdge

/-! # A pointwise estimate retaining the spatial weight -/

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

/-- Streaming and acceleration coefficients of the quartic test. -/
def spatialCost (P d : ℝ) := P ^ 3 * SI.light * secondLift d
def forceCost (P d : ℝ) := 5 * P ^ 2 * firstLift d
def valueCost (i : Fin 4) (d : ℝ) := SI.light / SI.rest i * firstLift d

theorem valueCost_nonneg (i : Fin 4) (hd : 0 < d) : 0 ≤ valueCost i d :=
  mul_nonneg (div_nonneg light_pos.le (SI.rest_pos _).le) (firstLift_nonneg hd)

theorem spatialCost_nonneg (hp : 0 < P) (d : ℝ) : 0 ≤ spatialCost P d :=
  mul_nonneg (mul_nonneg (by positivity) light_pos.le) (secondLift_nonneg _)

theorem forceCost_nonneg (P : ℝ) (hd : 0 < d) : 0 ≤ forceCost P d :=
  mul_nonneg (by positivity) (firstLift_nonneg hd)

theorem drift_lift (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hd : 0 < d)
    (k : κ ∈ Icc (0 : ℝ) 1) (e : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (a : Rate y i α) (hr : 0 < r) (ha : 0 < α) (hp : 0 < P)
    (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    |(corrected y i (liftCut κ χ) α r P).2.1 z| ≤
      r * valueCost i d + gain α *
        ((spatialCost P d + forceCost P d * ‖lorentz y i z‖) * χ z.2.1 ^ 2) := by
  have b := gain_pos ha
  by_cases t : z.2.2 = 0
  · rw [at_zero y i _ _ _ _ z t, abs_zero]
    have := valueCost_nonneg i hd
    have := spatialCost_nonneg hp d
    have := forceCost_nonneg P hd
    positivity
  refine (drift_bound y i (lift_smooth s κ) ha hr hp z h (a _ t)).trans ?_
  have j := lift_first s g k (e z.2.1)
  have l := lift_second s g k (e z.2.1)
  have u : χ z.2.1 ^ 2 ≤ 1 :=
    pow_le_one₀ (e _).1 (e _).2
  have c := light_pos
  have m := SI.rest_pos i
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ b.le)
  · rw [valueCost, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (j.trans (mul_le_of_le_one_right (firstLift_nonneg hd) u)) (by positivity)
  calc
    _ ≤ P ^ 3 * SI.light * (secondLift d * χ z.2.1 ^ 2) +
        5 * P ^ 2 * (firstLift d * χ z.2.1 ^ 2) * ‖lorentz y i z‖ := by
      have := firstLift_nonneg hd
      have := secondLift_nonneg d
      gcongr
    _ = _ := by unfold spatialCost forceCost; ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
