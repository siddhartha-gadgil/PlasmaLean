/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixSolve
public import Mathlib.Analysis.Complex.Hadamard

/-! # Midpoint interpolation on symmetric complex strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Set Complex.HadamardThreeLines

theorem strip_midpoint {r R A B : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (pr : 0 < r) (lt : r < R)
    (hol : ∀ z : ℂ, |z.im| < R → DifferentiableAt ℂ f z)
    (inner : ∀ z : ℂ, |z.im| < r → ‖f z‖ ≤ A)
    (outer : ∀ z : ℂ, |z.im| < R → ‖f z‖ ≤ B)
    {z : ℂ} (hz : |z.im| < (R+r)/2) : ‖f z‖^2 ≤ A*B := by
  have pR := pr.trans lt
  have pos : 0 < R+r := by positivity
  let d := 2*z.im/(R+r)
  have hd : |d| < 1 := by
    unfold d
    rw [abs_div, abs_of_pos pos, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
      div_lt_iff₀ pos]
    linarith
  let g := fun w : ℂ => (z.re : ℂ) + Complex.I * d * (r + w * (R-r))
  have im (w : ℂ) : (g w).im = d*(r+w.re*(R-r)) := by simp [g]
  have mem (w : ℂ) (hw : w ∈ verticalClosedStrip 0 1) : |(g w).im| < R := by
    change w.re ∈ Icc (0:ℝ) 1 at hw
    have a : 0 < r+w.re*(R-r) := add_pos_of_pos_of_nonneg pr
      (mul_nonneg hw.1 (sub_nonneg.mpr lt.le))
    rw [im,abs_mul,abs_of_pos a]
    exact (mul_lt_of_lt_one_left a hd).trans_le (by nlinarith [hw.2])
  have diff (w : ℂ) (hw : w ∈ verticalClosedStrip 0 1) :
      DifferentiableAt ℂ (f ∘ g) w :=
    (hol _ (mem w hw)).comp w (by unfold g; fun_prop)
  have hc : DiffContOnCl ℂ (f ∘ g) (verticalStrip 0 1) := by
    refine ⟨fun w hw => (diff w (Ioo_subset_Icc_self hw)).differentiableWithinAt, ?_⟩
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    exact fun w hw => (diff w hw).continuousAt.continuousWithinAt
  have bound : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip 0 1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact outer _ (mem w hw)
  have ha (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {0}) : ‖(f ∘ g) w‖ ≤ A := by
    change w.re = 0 at hw
    apply inner
    rw [im,hw,zero_mul,add_zero,abs_mul,abs_of_pos pr]
    exact mul_lt_of_lt_one_left pr hd
  have hb (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {1}) : ‖(f ∘ g) w‖ ≤ B := by
    change w.re = 1 at hw
    exact outer _ (mem w (show w.re ∈ Icc (0:ℝ) 1 by simp [hw]))
  have half : (1/2:ℂ).re = 1/2 := by norm_num
  have hm : (1/2:ℂ) ∈ verticalClosedStrip 0 1 := by
    change (1/2:ℂ).re ∈ Icc (0:ℝ) 1
    norm_num [half]
  have eq : g (1/2) = z := by
    apply Complex.ext
    · simp [g]
    · rw [im,half]
      unfold d
      field_simp
      ring
  have b := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ hm hc bound ha hb
  rw [Function.comp_apply,eq,half,show (1:ℝ)-1/2 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at b
  have pa := (norm_nonneg _).trans (inner 0 (by simp [pr]))
  have pb := (norm_nonneg _).trans (outer 0 (by simp [pR]))
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt pa, Real.sq_sqrt pb])

end PlasmaLean.Circular.Construction.Flow.RotationSeries
