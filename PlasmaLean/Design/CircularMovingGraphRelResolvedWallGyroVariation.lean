/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroDeflection

/-! # A pointwise bound with the true spherical damping and local field strength -/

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
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

variable {f g : Space → ℝ} {X Y : Space → Space} {k s w : ℝ}
open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}
variable {A₁ A₂ : Space}

theorem Frame.length (h : Frame k b n A₁ A₂) (q : Rate y i α)
    (a : 0 < α) (u : 0 < r) (z : Kinetic.State) :
    ‖combine (ratio i α r k z.2.2) A₁ A₂‖ ^ 2 ≤
      ‖n‖ ^ 2 / (drag y i z ^ 2 + ‖b‖ ^ 2) := by
  let w := ratio i α r k z.2.2
  have d : drag y i z * w ≤ ‖b‖ := by
    unfold w
    rw [drag_ratio q a u]
    exact (mul_le_of_le_one_right h.pos.le (soft_range u _).2).trans h.lower
  have e : 0 ≤ drag y i z * w := by
    unfold w
    rw [drag_ratio q a u]
    exact mul_nonneg h.pos.le (soft_range u _).1
  have l := h.pos.trans_le h.lower
  have m : 0 < drag y i z ^ 2 + ‖b‖ ^ 2 := by positivity
  have t : 0 < 1 + w ^ 2 := by positivity
  apply (h.combined w).trans
  rw [rotation]
  have f := pow_le_pow_left₀ e d 2
  field_simp
  nlinarith only [f, mul_le_mul_of_nonneg_right f (sq_nonneg ‖n‖)]

def spanSq (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (b n : Space) :=
  ‖SI.speed i z.2.2‖ ^ 2 * ‖n‖ ^ 2 /
    (damping y i z ^ 2 + (pace i z.2.2 * ‖b‖) ^ 2)

theorem span_eq (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (b n : Space) :
    spanSq y i z b n =
      ‖z.2.2‖ ^ 2 * (‖n‖ ^ 2 / (drag y i z ^ 2 + ‖b‖ ^ 2)) := by
  have p := pace_pos i z.2.2
  have f : damping y i z ^ 2 + (pace i z.2.2 * ‖b‖) ^ 2 =
      pace i z.2.2 ^ 2 * (drag y i z ^ 2 + ‖b‖ ^ 2) := by
    rw [drag]
    field_simp
  rw [spanSq, f, speed_norm, ← pace, mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_pos p 2).ne',
    mul_div_assoc]

theorem Frame.reach (h : Frame k b n A₁ A₂) (q : Rate y i α)
    (a : 0 < α) (u : 0 < r) (z : Kinetic.State) :
    ‖z.2.2‖ ^ 2 * ‖combine (ratio i α r k z.2.2) A₁ A₂‖ ^ 2 ≤ spanSq y i z b n :=
  (mul_le_mul_of_nonneg_left (h.length q a u z) (sq_nonneg _)).trans_eq (span_eq ..).symm

theorem variance_abs (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (V : Space) :
    |variance y i z V| ≤ |damping y i z| * (‖z.2.2‖ ^ 2 * ‖V‖ ^ 2) := by
  rw [variance, abs_mul, ← area, abs_of_nonneg (sq_nonneg ‖cross z.2.2 V‖),
    area]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (abs_nonneg _)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
