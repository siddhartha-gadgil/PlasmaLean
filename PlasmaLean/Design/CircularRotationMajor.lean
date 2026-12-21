/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularExactGerm


/-! # Summable Fourier weights for a rotation on a complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

theorem majorant {σ : ℝ} (p : 0 < σ) (u : σ ≤ 1) (n : ℕ) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∑' k, M k) ≤ 6*2^n*n.factorial/σ^(n+1) ∧
      ∀ k : ℤ, |(k:ℝ)|^n * Real.exp (-(σ*|(k:ℝ)|)) ≤ M k := by
  have half := half_pos p
  have e : σ/2 ≤ exp (σ/2) - 1 := by linarith [add_one_le_exp (σ/2)]
  have h : (exp (σ/2) + 1)/(exp (σ/2) - 1) ≤ 3/(σ/2) := by
    apply (div_le_div_iff₀ (half.trans_le e) half).mpr
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : σ/2 ≤ 1) (half.trans_le e).le]
  let C := (n.factorial:ℝ)/(σ/2)^n
  have sum := (mode_sum_one half).mul_left C
  refine ⟨_,sum.summable,?_,?_⟩
  · rw [sum.tsum_eq]
    refine (mul_le_mul_of_nonneg_left h (by unfold C; positivity : 0 ≤ C)).trans ?_
    apply le_of_eq
    unfold C
    rw [div_pow,pow_succ]
    field_simp
    ring
  · intro k
    have b := exp_power (abs_nonneg (k:ℝ)) half n
    convert mul_le_mul_of_nonneg_right b (exp_pos (-(σ/2*|(k:ℝ)|))).le using 1
    rw [mul_assoc,← exp_add]
    ring_nf

theorem wave_bound {s σ : ℝ} {z : ℂ} (h : |z.im| < s-σ) (k : ℤ) :
    Real.exp (-(s*|(k:ℝ)|)) * ‖Complex.exp (Complex.I*k*z)‖ ≤
      Real.exp (-(σ*|(k:ℝ)|)) := by
  rw [Complex.norm_exp,← exp_add,exp_le_exp,mul_assoc Complex.I,Complex.I_mul_re]
  simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero]
  have a := neg_le_abs ((k:ℝ)*z.im)
  rw [abs_mul] at a
  linarith [mul_le_mul_of_nonneg_left h.le (abs_nonneg (k:ℝ))]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
