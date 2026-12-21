/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDefs

/-! # Fourier character estimates and periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

theorem phaseK_bound (k : Mode) : ‖phaseK k‖ ≤ lengthK k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold lengthK; positivity)
  intro z
  rw [phaseK_apply, norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, lengthK, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _))

theorem wave_bound {z : Angles} {s : ℝ} (hz : z ∈ strip s) (k : Mode) :
    ‖wave k z‖ ≤ Real.exp (s * lengthK k) := by
  rw [wave, Complex.norm_exp, Real.exp_le_exp, phaseK_apply, Complex.I_mul_re]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, lengthK]
  refine (neg_le_abs _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, mul_comm s, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hz.1.le (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg _))

theorem wave_a (k : Mode) (x y : ℂ) :
    wave k (x+2*Real.pi,y) = wave k (x,y) := by
  have h : phaseK k (x+2*Real.pi,y) = phaseK k (x,y) +
      (k.1:ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [phaseK_apply]
    ring
  rw [wave, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, wave]

theorem wave_u (k : Mode) (x y : ℂ) :
    wave k (x,y+2*Real.pi) = wave k (x,y) := by
  have h : phaseK k (x,y+2*Real.pi) = phaseK k (x,y) +
      (k.2:ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [phaseK_apply]
    ring
  rw [wave, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, wave]

end PlasmaLean.Circular.CoilControl.Newton
