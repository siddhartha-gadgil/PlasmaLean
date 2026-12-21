/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapMatch

/-! # Exact cancellation at separated windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

def frequencyBox (γ δ a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ retained (γ/2) 6 ∧ p.2 ∈ retained (γ/2) 6 ∧
    |p.1-a| ≤ δ ∧ |p.2-b| ≤ δ}

/-- The two centres have exponent three. On the retained box the period
has the indicated first-order term and weighted Lipschitz remainder. -/
structure PeriodLaw (γ δ a b A C t b₁ : ℝ) (B E : ℝ × ℝ → ℝ) : Prop where
  positive : 0 < γ
  bound : γ ≤ 2
  width : 0 < δ
  slope : 0 < A
  middle : a ∈ retained γ 3
  outer : b ∈ retained γ 3
  central : B (a,b) = 0
  form : ∀ p ∈ frequencyBox γ δ a b, B p = b₁ + (p.2 - p.1)/A + E p
  control : ∀ p ∈ frequencyBox γ δ a b, ∀ q ∈ frequencyBox γ δ a b,
    δ * |E p - E q| ≤ C*(t+δ^2)*dist p q

/-- At this pair the middle meridian increment b₁ can be cancelled.
Exponent-ten targets for the exterior return approach from both sides. -/
structure Matched (γ δ a b : ℝ) (B : ℝ × ℝ → ℝ) (x y : ℝ) : Prop where
  mem : (x,y) ∈ frequencyBox γ δ a b
  irrational₁ : Irrational x
  irrational₂ : Irrational y
  cancel : B (x,y) = 0
  unique : ∀ z, (x,z) ∈ frequencyBox γ δ a b → B (x,z) = 0 → z = y
  barriers : ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∃ z ∈ Ioo y (y+r), z ∈ retained (γ/4) 10) ∧
    (∃ z ∈ Ioo (y-r) y, z ∈ retained (γ/4) 10)

variable {γ δ a b A C t b₁ : ℝ} {B E : ℝ × ℝ → ℝ}

theorem PeriodLaw.separated (d : PeriodLaw γ δ a b A C t b₁ B E)
    (small : 2*A*C*(t+δ^2) ≤ δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+2*h), Matched γ δ a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-2*h) b, Matched γ δ a b B x y) := by
  have hp := d.positive
  have half := half_pos hp
  have mem : (a,b) ∈ frequencyBox γ δ a b :=
    ⟨retained_mono hp d.middle (by norm_num : 3 ≤ 6),
     retained_mono hp d.outer (by norm_num : 3 ≤ 6),by simp [d.width.le],by simp [d.width.le]⟩
  have lip := period_lip d.slope d.width small d.form d.control
  obtain ⟨g,eq,lg,ag,mono,root⟩ := root_graph (f := fun p => A*B p) mem
    (by simp [d.central]) lip
  have dg (x) : |g x-b| ≤ 2*|x-a| := by
    simpa [Real.dist_eq,eq] using lg.dist_le_mul x a
  filter_upwards [simultaneous hp d.bound d.middle d.outer (by norm_num : 3+2 ≤ 6)
    eq lg ag,(eventually_lt_nhds (half_pos d.width)).filter_mono nhdsWithin_le_nhds]
    with h good hh
  have atRoot (x) (hx : |x-a| < h) (mx : x ∈ retained (γ/2) 6)
      (my : g x ∈ retained (γ/2) 6) : Matched γ δ a b B x (g x) := by
    have p : (x,g x) ∈ frequencyBox γ δ a b := ⟨mx,my,by dsimp; linarith [d.width],by dsimp; linarith [dg x]⟩
    refine ⟨p,retained_irrational half mx,retained_irrational half my,
      (mul_eq_zero.mp ((root x _ p).mpr rfl)).resolve_left d.slope.ne',?_,?_⟩
    · intro z hz ze
      exact ((root x z hz).mp (by simp [ze])).symm
    · rw [show γ/4 = γ/2/2 by ring]
      exact retained_sides half (by linarith [d.bound]) my (by norm_num)
  obtain ⟨⟨x,hx,mx,nx⟩,⟨z,hz,mz,nz⟩⟩ := good
  have ex : |x-a| < h := by rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
  have ez : |z-a| < h := by rw [abs_of_neg (sub_neg.mpr hz.2)]; linarith [hz.1]
  refine ⟨⟨x,hx,g x,⟨eq ▸ mono hx.1,?_⟩,atRoot x ex mx nx⟩,
    ⟨z,hz,g z,⟨?_,eq ▸ mono hz.2⟩,atRoot z ez mz nz⟩⟩
  · linarith [(le_abs_self (g x-b)).trans (dg x)]
  · linarith [(neg_le_abs (g z-b)).trans (dg z)]

end PlasmaLean.Circular.CoilControl
