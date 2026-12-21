/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Separation of pressure roots in a dyadic interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

theorem drop_slope {b : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {h m L : ℝ} (hm : 0 < m)
    (root : ∀ t ∈ Ioc (h/2) h, b (w t) t = 0)
    (lip : ∀ x ∈ Ioc (h/2) h, ∀ y ∈ Ioc (h/2) h,
      |b (w x) y - b (w y) y| ≤ L * dist (w x) (w y))
    (der : ∀ x ∈ Ioc (h/2) h, ∀ y ∈ Ioc (h/2) h,
      ∃ d : ℝ, HasDerivAt (b (w x)) d y ∧ m ≤ |d|) :
    ∀ x ∈ Ioc (h/2) h, ∀ y ∈ Ioc (h/2) h,
      dist x y ≤ L/m * dist (w x) (w y) := by
  have step (x) (hx : x ∈ Ioc (h/2) h) (y) (hy : y ∈ Ioc (h/2) h) (lt : x < y) :
      dist x y ≤ L/m * dist (w x) (w y) := by
    have sub : Icc x y ⊆ Ioc (h/2) h := Icc_subset_Ioc hx.1 hy.2
    have diff : DifferentiableOn ℝ (b (w x)) (Icc x y) := by
      intro t ht
      obtain ⟨_,hd,_⟩ := der x hx t (sub ht)
      exact hd.differentiableAt.differentiableWithinAt
    obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope (b (w x)) lt diff.continuousOn
      (diff.mono Ioo_subset_Icc_self)
    obtain ⟨d,hd,bd⟩ := der x hx c (sub (Ioo_subset_Icc_self hc))
    rw [← hd.deriv,eq,abs_div] at bd
    have scale := (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr lt.ne'))).mp bd
    rw [root x hx,← root y hy] at scale
    rw [dist_comm,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
    exact scale.trans (lip x hx y hy)
  intro x hx y hy
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact step x hx y hy lt
  · simp
  · rw [dist_comm,dist_comm (w x)]
    exact step y hy x hx gt

end PlasmaLean.Circular.CoilControl
