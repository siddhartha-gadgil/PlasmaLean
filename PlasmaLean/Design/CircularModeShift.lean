/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeContour
public import PlasmaLean.Design.CircularModeCoeff

/-! # Exponential decay of Fourier coefficients on a strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Complex

/-- Shift in the direction in which the Fourier factor decreases. -/
theorem coeff_bound {s M : ℝ} {f : ℂ → ℂ}
    (hol : ∀ z : ℂ, |z.im| < s → DifferentiableAt ℂ f z)
    (per : ∀ z, f (z + 2 * Real.pi) = f z)
    (bd : ∀ z : ℂ, |z.im| < s → ‖f z‖ ≤ M) {r : ℝ} (pr : 0 < r) (rs : r < s)
    (j : ℤ) : ‖coeff1 (fun t => f t) j‖ ≤ M * Real.exp (-(r*|(j:ℝ)|)) := by
  obtain ⟨y,hy,decay⟩ : ∃ y : ℝ, |y| < s ∧ (j:ℝ)*y = -(r*|(j:ℝ)|) := by
    rcases le_total 0 (j:ℝ) with h | h
    · refine ⟨-r, by rwa [abs_neg, abs_of_pos pr], ?_⟩
      rw [abs_of_nonneg h]; ring
    · refine ⟨r, by rwa [abs_of_pos pr], ?_⟩
      rw [abs_of_nonpos h]; ring
  let g := fun z : ℂ => f z * exp (-I*j*z)
  have hg (z : ℂ) (hz : |z.im| < s) : DifferentiableAt ℂ g z :=
    (hol z hz).mul (by fun_prop)
  have pg (z : ℂ) : g (z + 2 * Real.pi) = g z := by
    unfold g
    rw [per, mul_add, exp_add, show -I*j*(2*Real.pi) = ((-j : ℤ) : ℂ)*(2*Real.pi*I)
      by push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]
  have bound (t : ℝ) : ‖g (t + y*I)‖ ≤ M * Real.exp (-(r*|(j:ℝ)|)) := by
    have im : |((t:ℂ) + y*I).im| < s := by simpa using hy
    have re : (-I*j*(t+y*I)).re = (j:ℝ)*y := by simp [mul_re,mul_im]
    unfold g
    rw [norm_mul,norm_exp,re,decay]
    exact mul_le_mul_of_nonneg_right (bd _ im) (Real.exp_pos _).le
  have hp := Real.pi_pos
  change ‖(2*(Real.pi:ℂ))⁻¹ * ∫ t : ℝ in 0..2*Real.pi, g t‖ ≤ _
  rw [strip_shift hg pg hy,norm_mul,norm_inv,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  apply le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => bound t)) (by positivity))
  rw [sub_zero,abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  exact le_of_eq (by field_simp)

end PlasmaLean.Circular.CoilControl.Newton
