/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBonus

/-! # A lower estimate for both signs of approach -/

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

theorem standard (z : Kinetic.State) (h : z.2.1 ∉ risk φ ζ)
    {a : ℝ} (g : a ≤ debit B C δ)
    (j : z.2.1 ∉ trace φ ζ δ → a = 0) :
    a ≤ bill φ ζ B C δ r z.2.1 := by
  unfold bill flag
  rw [indicator_of_notMem h, mul_zero, add_zero]
  by_cases v : z.2.1 ∈ trace φ ζ δ
  · rwa [indicator_of_mem v, mul_one]
  rw [indicator_of_notMem v, j v, mul_zero]

theorem Budget.value_bound (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (z : Kinetic.State) :
    |(sensor y i ζ φ δ u).1 z| ≤ bill φ ζ B C δ r z.2.1 := by
  have h₀ := b.value_cap co e f z
  by_cases h : z.2.1 ∈ risk φ ζ
  · have := zero_lt_one.trans_le co.cap
    have := zero_lt_one.trans_le b.one
    have := e.trans_le f
    rw [bill, show flag (risk φ ζ) z.2.1 = 1 from indicator_of_mem h _, mul_one, extra]
    exact h₀.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (prices co b.one this e.le).1 (flag_nonneg ..))))
  apply standard z h h₀
  intro v
  rw [(silent (e.trans_le f) v h (u := u) (y := y) (i := i)).1, abs_zero]

theorem Budget.payment (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ)
    (l : |u.2.1 z| ≤ B * r) :
    |low y i ζ φ δ u z| + δ⁻¹ * (C * (B * r)) * flag (risk φ ζ) z.2.1 ≤
      bill φ ζ B C δ r z.2.1 := by
  have c := b.low_cost co e f z l
  by_cases h : z.2.1 ∈ risk φ ζ
  · have s := mul_nonneg (prices co b.one (e.trans_le f) e.le).1
      (flag_nonneg (trace φ ζ δ) z.2.1)
    unfold bill extra
    rw [show flag (risk φ ζ) z.2.1 = 1 from indicator_of_mem h _,mul_one,mul_one]
    exact (add_le_add_left c _).trans (le_add_of_nonneg_left s)
  rw [show flag (risk φ ζ) z.2.1 = 0 from indicator_of_notMem h _,mul_zero,add_zero]
  apply standard z h c
  intro v
  rw [(silent (e.trans_le f) v h (u := u) (y := y) (i := i)).2, abs_zero]

theorem Budget.credit (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (p : 0 < δ) (e : 0 < r) (j : 0 < n)
    (w : work i φ u z ∈ Icc 0 (B * r)) (m : z ∈ T → n * r ≤ work i φ u z) :
    bonus R n r δ * flag T z ≤ high i ζ φ δ u z +
      δ⁻¹ * (C * (B * r)) * flag (risk φ ζ) z.2.1 := by
  have := zero_lt_one.trans_le b.one
  have := zero_lt_one.trans_le co.cap
  have l := mul_nonneg (show 0 ≤ δ⁻¹ * (C * (B * r)) by positivity)
    (flag_nonneg (risk φ ζ) z.2.1)
  by_cases g : z ∈ T
  · rw [show flag T z = 1 from indicator_of_mem g _,mul_one]
    exact (b.high_bonus co p e j g (m g)).trans (le_add_of_nonneg_right l)
  rw [show flag T z = 0 from indicator_of_notMem g _,mul_zero]
  by_cases t : z.2.1 ∈ risk φ ζ
  · rw [show flag (risk φ ζ) z.2.1 = 1 from indicator_of_mem t _,mul_one]
    linarith only [(abs_le.mp (b.high_paid co p w)).1]
  exact add_nonneg (b.high_free p t w.1) l

theorem Budget.account (b : Budget D y i ζ φ u δ r B n T)
    (co : Curvature C R) (e : 0 < r) (f : r ≤ δ) (j : 0 < n) :
    Account D y i (sensor y i ζ φ δ u) T (trace φ ζ δ) (risk φ ζ)
      (bonus R n r δ) (debit B C δ) (extra B C δ r) := by
  refine ⟨sensor_mem b.smooth b.chart b.test δ, b.value_bound co e f, ?_⟩
  filter_upwards [b.active] with z w
  change _ ≤ _ + bill φ ζ B C δ r z.2.1
  rw [split b.chart (e.trans_le f)]
  have k := b.credit co (e.trans_le f) e j (z := z) w.2.1 w.2.2
  have g := b.payment co e f (z := z) w.1
  linarith only [k,g,neg_le_abs (low y i ζ φ δ u z)]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
