/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Quadratic remainder bounds along line segments -/

public section
namespace PlasmaLean.Circular
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x v : E} {M : ℝ}

/-- A bound on the variation of the differential along the segment
controls the error of the first-order approximation at its endpoint. -/
theorem quadratic_remainder
    (diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (x+t • v))
    (lip : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ f (x+t • v) - fderiv ℝ f x‖ ≤ M*‖v‖) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M*‖v‖^2 := by
  let r := fun t : ℝ => f (x+t • v) - f x - t • fderiv ℝ f x v
  let d := fun t : ℝ => (fderiv ℝ f (x+t • v) - fderiv ℝ f x) v
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt r (d t) t := by
    have hp : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hl : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x v) (fderiv ℝ f x v) t := by
      simpa using (hasDerivAt_id' t).smul_const (fderiv ℝ f x v)
    exact (((diff t ht).hasFDerivAt.comp_hasDerivAt t hp).sub_const (f x)).sub hl
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : ‖d t‖ ≤ M*‖v‖^2 := by
    rw [sq,← mul_assoc]
    exact (fderiv ℝ f (x+t • v) - fderiv ℝ f x).le_of_opNorm_le (lip t ht) v
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [r] using h

/-- A uniform second derivative bound implies the needed variation
estimate on every initial subsegment. -/
theorem fderiv_segment_bound
    (diff₂ : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (fderiv ℝ f) (x+t • v))
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x+t • v)‖ ≤ M) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ f (x+t • v) - fderiv ℝ f x‖ ≤ M*‖v‖ := by
  let D := fun t : ℝ => fderiv ℝ f (x+t • v)
  let d := fun t : ℝ => fderiv ℝ (fderiv ℝ f) (x+t • v) v
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt D (d t) t := by
    have hp : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (diff₂ t ht).hasFDerivAt.comp_hasDerivAt t hp
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : ‖d t‖ ≤ M*‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) (x+t • v)).le_of_opNorm_le (bound t ht) v
  intro t ht
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hb (left_mem_Icc.mpr zero_le_one) ht
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  have hp := (norm_nonneg _).trans (hb t ht)
  simpa [D] using h.trans (mul_le_of_le_one_right hp ht.2)

/-- A segment-wise C² remainder estimate using only an operator norm bound. -/
theorem quadratic_remainder_of_second
    (smooth : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (x+t • v))
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x+t • v)‖ ≤ M) :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M*‖v‖^2 := by
  apply quadratic_remainder (fun t ht => (smooth t ht).differentiableAt (by norm_num))
  apply fderiv_segment_bound _ bound
  intro t ht
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) (x+t • v) :=
    (smooth t ht).fderiv_right (by norm_num)
  exact h.differentiableAt one_ne_zero

end PlasmaLean.Circular
