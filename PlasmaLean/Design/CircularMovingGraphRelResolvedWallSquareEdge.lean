/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareSlope

/-! # A quadratic absolute error at the kinetic endpoints -/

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

/-- Endpoint penalty at a chosen relative slack κ. -/
def edge (P d κ : ℝ) := ((2 * P) ^ 3 * firstLift d) ^ 2 / (2 * κ)

theorem edge_nonneg (P d : ℝ) (k : 0 < κ) : 0 ≤ edge P d κ := by
  unfold edge
  positivity

theorem split_edge (g a v : ℝ) (k : 0 < κ) :
    g * (a * v ^ 2) ≤ κ / 2 * v ^ 4 + g ^ 2 * (a ^ 2 / (2 * κ)) := by
  field_simp
  nlinarith only [sq_nonneg (κ * v ^ 2 - g * a)]

/-- One test can pay the cost of arriving at the target and use only a
relative increase in the charge for incoming records. -/
theorem edge_bounds (y : SI.System W) (i : Fin 4)
    (s : ContDiff ℝ ∞ χ) (g : Localized χ S d)
    (k : κ ∈ Ioc (0 : ℝ) 1) (e : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (ha : 0 < α) (hp : 0 < P) (z : Kinetic.State) :
    let u := corrected y i (liftCut κ χ) α r P
    let E := gain α ^ 2 * edge P d κ
    χ z.2.1 ^ 4 ≤ u.1 z + E ∧ u.1 z ≤ (1 + κ) * χ z.2.1 ^ 4 + E := by
  have a := value_bound y i (liftCut κ χ) hr ha hp z
  have j := lift_first s g (Ioc_subset_Icc_self k) (e z.2.1)
  have m := a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j (by positivity))
    (gain_pos ha).le)
  rw [← mul_assoc ((2 * P) ^ 3)] at m
  obtain ⟨p, q⟩ := abs_le.mp (m.trans (split_edge _ _ _ k.1))
  dsimp only [liftCut] at p q
  dsimp only [edge]
  constructor <;> linarith only [p, q]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
