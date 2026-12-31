/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBudget

/-! # Terms away from the second derivative in the normal detector -/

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

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

theorem prices (co : Curvature C R) (j : 1 ≤ B) (p : 0 < δ) (e : 0 ≤ r) :
    0 ≤ debit B C δ ∧ 0 ≤ extra B C δ r := by
  have := zero_lt_one.trans_le co.cap
  have := zero_lt_one.trans_le j
  unfold extra debit price
  constructor <;> positivity

theorem Budget.first (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (z : Kinetic.State) :
    |(layer y i φ δ u).1 z| ≤ 2 * C * B * δ := by
  have := zero_lt_one.trans_le co.cap
  have a := e.trans_le f
  rw [layer_value]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos a]
  refine (add_le_add (mul_le_mul_of_nonneg_left (co.val _) a.le)
    (mul_le_mul (co.first _) (b.value z) (abs_nonneg _) this.le)).trans ?_
  have o : δ ≤ B * δ := le_mul_of_one_le_left a.le b.one
  have v : B * r ≤ B * δ := mul_le_mul_of_nonneg_left f (zero_le_one.trans b.one)
  linarith only [mul_le_mul_of_nonneg_left o this.le,
    mul_le_mul_of_nonneg_left v this.le]

def low (y : SI.System W) (i : Fin 4) (ζ φ : Space → ℝ)
    (δ : ℝ) (u : Jet Kinetic.State) (z : Kinetic.State) :=
  ζ z.2.1 * (deriv bend (level φ δ z.2.1) * u.2.1 z) +
    (layer y i φ δ u).1 z * normal i ζ z

theorem Budget.value_cap (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (z : Kinetic.State) :
    |(sensor y i ζ φ δ u).1 z| ≤ debit B C δ := by
  have h₁ : |ζ z.2.1| ≤ 1 := (abs_of_nonneg (b.unit _).1).trans_le (b.unit _).2
  have := zero_lt_one.trans_le co.cap
  have := zero_lt_one.trans_le b.one
  have := e.trans_le f
  rw [sensor_value, abs_mul, debit, price]
  refine (mul_le_mul h₁ (b.first co e f z) (abs_nonneg _) zero_le_one).trans ?_
  have g := (show 0 ≤ C * B * δ by positivity)
  linarith only [g, mul_le_mul_of_nonneg_left b.one g]

theorem Budget.low_cost (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (z : Kinetic.State)
    (h : |u.2.1 z| ≤ B * r) :
    |low y i ζ φ δ u z| ≤ debit B C δ := by
  have v := zero_lt_one.trans_le co.cap
  have w := zero_lt_one.trans_le b.one
  have a := e.trans_le f
  have k := mul_le_mul_of_nonneg_left b.one (show 0 ≤ C * B * δ by positivity)
  have g := (show 0 ≤ C * B * δ by positivity)
  have h₁ : |ζ z.2.1| ≤ 1 := (abs_of_nonneg (b.unit _).1).trans_le (b.unit _).2
  unfold debit price
  unfold low
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have m := h.trans (mul_le_mul_of_nonneg_left f w.le)
  refine (add_le_add (mul_le_mul h₁ (mul_le_mul (co.first _) m (abs_nonneg _) v.le)
    (by positivity) zero_le_one)
    (mul_le_mul (b.first co e f z) (b.speed z) (abs_nonneg _) (by positivity))).trans ?_
  linarith only [g,k]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
