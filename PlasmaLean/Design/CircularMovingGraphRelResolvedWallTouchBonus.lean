/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchOff

/-! # Positive contribution of the normal momentum on a spatial patch -/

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

def work (i : Fin 4) (φ : Space → ℝ) (u : Jet Kinetic.State) (z : Kinetic.State) :=
  (u.1 z - φ z.2.1) * normal i φ z

def high (i : Fin 4) (ζ φ : Space → ℝ) (δ : ℝ) (u : Jet Kinetic.State) (z : Kinetic.State) :=
  ζ z.2.1 * (δ⁻¹ * deriv (deriv bend) (level φ δ z.2.1) * work i φ u z)

theorem split (b : ContDiff ℝ ∞ φ) (p : 0 < δ)
    (y : SI.System W) (i : Fin 4) (ζ : Space → ℝ) (u : Jet Kinetic.State) (z : Kinetic.State) :
    (sensor y i ζ φ δ u).2.1 z = high i ζ φ δ u z + low y i ζ φ δ u z := by
  rw [sensor_drift, layer_drift b p]
  unfold high work low
  ring

theorem Budget.high_bonus (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (p : 0 < δ) (s : 0 < r) (j : 0 < n)
    (h : z ∈ T) (w : n * r ≤ work i φ u z) :
    bonus R n r δ ≤ high i ζ φ δ u z := by
  obtain ⟨a,e⟩ := b.center z h
  have k : |level φ δ z.2.1| ≤ 1 / 8 := by
    rw [level, inv_mul_eq_div, abs_div, abs_of_pos p, div_le_iff₀ p]
    linarith
  rw [high, a, one_mul, bonus, ← mul_assoc]
  have w₀ := (mul_pos j s).le
  have w₁ := co.positive.le.trans (co.gain _ k)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (co.gain _ k) (by positivity))
    w w₀ (mul_nonneg (by positivity) w₁)

theorem Budget.high_free (b : Budget D y i ζ φ u δ r B n T)
    (p : 0 < δ) (h : z.2.1 ∉ risk φ ζ) (w : 0 ≤ work i φ u z) :
    0 ≤ high i ζ φ δ u z := by
  by_cases s : z.2.1 ∈ tsupport ζ
  · have k : level φ δ z.2.1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr p).le (not_lt.mp fun e => h ⟨s,e⟩)
    exact mul_nonneg (b.unit _).1
      (mul_nonneg (mul_nonneg (inv_pos.mpr p).le (bend_convex k)) w)
  have e := image_eq_zero_of_notMem_tsupport s
  simp [high,e]

theorem Budget.high_paid (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (p : 0 < δ)
    (w : work i φ u z ∈ Icc 0 (B * r)) :
    |high i ζ φ δ u z| ≤ δ⁻¹ * (C * (B * r)) := by
  have := zero_lt_one.trans_le co.cap
  have := zero_lt_one.trans_le b.one
  have := w.1
  rw [high,abs_mul,abs_of_nonneg (b.unit _).1,abs_mul,abs_mul,
    abs_of_pos (inv_pos.mpr p), abs_of_nonneg w.1]
  refine (mul_le_of_le_one_left (by positivity) (b.unit _).2).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (co.second _) (inv_pos.mpr p).le) w.2
    w.1 (by positivity)

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
