/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal square roots at moving mirrors

The two endpoint distances determine the integral, including when a
mirror coincides with either endpoint. Among mirrors in a fixed window
the largest integral occurs at its centre.
-/

@[expose] public section
namespace PlasmaLean.Circular
open Real Set MeasureTheory intervalIntegral
open scoped Interval

private theorem half_root {d : ℝ} (hd : 0 ≤ d) :
    IntervalIntegrable (fun t : ℝ => (√|t|)⁻¹) volume 0 d ∧
      (∫ t in (0:ℝ)..d, (√|t|)⁻¹) = 2*√d := by
  have h : EqOn (fun t : ℝ => (√|t|)⁻¹) (fun t : ℝ => t^(-(1/2:ℝ))) [[0,d]] := by
    rw [uIcc_of_le hd]
    intro t ht
    dsimp only
    rw [abs_of_nonneg ht.1, Real.rpow_neg ht.1, Real.sqrt_eq_rpow]
  constructor
  · apply (intervalIntegrable_rpow' (r := -(1/2:ℝ)) (by norm_num)).congr_uIoo
    exact h.symm.mono uIoo_subset_uIcc_self
  · rw [integral_congr h, integral_rpow (Or.inl (by norm_num)),
      show -(1/2:ℝ)+1 = 1/2 by norm_num, Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
    ring

/-- Exact integral for an asymmetric bracket containing the singularity. -/
theorem root_integral {a l r : ℝ} (hl : l ≤ a) (hr : a ≤ r) :
    IntervalIntegrable (fun t => (√|t-a|)⁻¹) volume l r ∧
      (∫ t in l..r, (√|t-a|)⁻¹) = 2*√(a-l)+2*√(r-a) := by
  obtain ⟨il,vl⟩ := half_root (sub_nonneg.mpr hl)
  obtain ⟨ir,vr⟩ := half_root (sub_nonneg.mpr hr)
  have left : IntervalIntegrable (fun t => (√|t-a|)⁻¹) volume l a := by
    simpa only [sub_sub_cancel, sub_zero, abs_sub_comm a] using il.symm.comp_sub_left a
  have right : IntervalIntegrable (fun t => (√|t-a|)⁻¹) volume a r := by
    simpa only [zero_add, sub_add_cancel] using ir.comp_sub_right a
  refine ⟨left.trans right, ?_⟩
  rw [← integral_add_adjacent_intervals left right]
  congr 1
  · have he := integral_comp_sub_left (a := l) (b := a) (fun t : ℝ => (√|t|)⁻¹) a
    simpa only [abs_sub_comm a, sub_self, vl] using he
  · have he := integral_comp_sub_right (a := a) (b := r) (fun t : ℝ => (√|t|)⁻¹) a
    simpa only [sub_self,vr] using he

/-- The moving-root integral over a window centred on the root. -/
theorem shifted_root (a : ℝ) {δ : ℝ} (h : 0 ≤ δ) :
    IntervalIntegrable (fun t => (√|t-a|)⁻¹) volume (a-δ) (a+δ) ∧
      (∫ t in a-δ..a+δ, (√|t-a|)⁻¹) = 4*√δ := by
  obtain ⟨hi,hv⟩ := root_integral (sub_le_self a h) (le_add_of_nonneg_right h)
  refine ⟨hi,hv.trans ?_⟩
  rw [sub_sub_cancel, add_sub_cancel_left]
  ring

/-- A uniform and sharp tail estimate when the root moves within the window. -/
theorem shifted_root_bound {a b δ : ℝ} (h : |a-b| ≤ δ) :
    IntervalIntegrable (fun t => (√|t-a|)⁻¹) volume (b-δ) (b+δ) ∧
      (∫ t in b-δ..b+δ, (√|t-a|)⁻¹) ≤ 4*√δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hl : b-δ ≤ a := by linarith
  have hr : a ≤ b+δ := by linarith
  obtain ⟨hi,hv⟩ := root_integral hl hr
  refine ⟨hi, le_trans hv.le ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hl), Real.sq_sqrt (sub_nonneg.mpr hr),
    Real.sq_sqrt ((abs_nonneg _).trans h), sq_nonneg (√(a-(b-δ)) - √(b+δ-a))]


/-- Enlarged-window bound, for comparisons to a centred bracket of twice the radius. -/
theorem shifted_root_double {a b δ : ℝ} (h : |a-b| ≤ δ) :
    (∫ t in b-δ..b+δ, (√|t-a|)⁻¹) ≤ 4*√(2*δ) := by
  apply (shifted_root_bound h).2.trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [(abs_nonneg _).trans h]))
    (by norm_num)

end PlasmaLean.Circular
