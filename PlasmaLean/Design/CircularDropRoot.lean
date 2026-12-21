/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Root of an interpolated pressure period on a fixed winding interval -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Set

theorem drop_root {a r l K h : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (hl : 0 < l)
    (small : K*h ≤ l*r) (fa : |f a| ≤ K*h) (ct : ContinuousOn f (Icc (a-r) (a+r)))
    (low : ∀ x ∈ Icc (a-r) (a+r), ∀ y ∈ Icc (a-r) (a+r), x ≤ y → l*(y-x) ≤ f y - f x) :
    ∃ x ∈ Icc (a-r) (a+r), f x = 0 ∧ |x-a| ≤ (K/l)*h := by
  have ha : a ∈ Icc (a-r) (a+r) := ⟨by linarith,by linarith⟩
  have le := ha.1.trans ha.2
  obtain ⟨neg,pos⟩ := abs_le.mp fa
  have left := low _ (left_mem_Icc.mpr le) a ha ha.1
  have right := low a ha _ (right_mem_Icc.mpr le) ha.2
  have h0 : (0 : ℝ) ∈ Icc (f (a-r)) (f (a+r)) := ⟨by linarith,by linarith⟩
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc le ct h0
  refine ⟨x,hx,hz,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  rcases le_total a x with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith [low a ha x hx e]
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linarith [low x hx a ha e]

end PlasmaLean.Circular.CoilControl
