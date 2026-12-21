/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Derivative and variation estimates on a short interval -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Set

theorem secant_step {f g : ℝ → ℝ} {x r A B : ℝ} (hr : 0 < r)
    (der : ∀ t ∈ Icc x (x+r), HasDerivAt f (g t) t)
    (low : ∀ t ∈ Icc x (x+r), |f t| ≤ A)
    (lip : ∀ t ∈ Icc x (x+r), |g t - g x| ≤ B) :
    |g x| ≤ 2*A/r + B := by
  have h : x < x+r := by linarith
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y hy => (der y hy).continuousAt.continuousWithinAt)
    (fun y hy => der y (Ioo_subset_Icc_self hy))
  have d : |g t| ≤ 2*A/r := by
    rw [e,add_sub_cancel_left,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
      linarith [low _ (left_mem_Icc.mpr h.le),low _ (right_mem_Icc.mpr h.le)])) hr.le
  have c := lip t (Ioo_subset_Icc_self ht)
  rw [abs_sub_comm] at c
  calc
    |g x| = |g t + (g x - g t)| := by rw [add_sub_cancel]
    _ ≤ |g t| + |g x - g t| := abs_add_le _ _
    _ ≤ _ := add_le_add d c

theorem variation_step {f g : ℝ → ℝ} {x r B : ℝ} (hr : 0 < r)
    (der : ∀ t ∈ Icc x (x+r), HasDerivAt f (g t) t)
    (bd : ∀ t ∈ Icc x (x+r), |g t| ≤ B) :
    ∀ t ∈ Icc x (x+r), |f t - f x| ≤ B*r := by
  intro t ht
  have hb := (abs_nonneg _).trans (bd t ht)
  rcases ht.1.eq_or_lt with e|h
  · simp [e,mul_nonneg hb hr.le]
  have sub : Icc x t ⊆ Icc x (x+r) := Icc_subset_Icc_right ht.2
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y hy => (der y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => der y (sub (Ioo_subset_Icc_self hy)))
  have eq := (eq_div_iff (sub_pos.mpr h).ne').mp e
  rw [← eq,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul (bd u (sub (Ioo_subset_Icc_self hu))) (by linarith [ht.2])
    (sub_nonneg.mpr h.le) hb

end PlasmaLean.Circular.CoilControl
