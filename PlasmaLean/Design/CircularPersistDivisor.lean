/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationDivisor
public import PlasmaLean.Theory.Circular.SmallDivisor

/-! # Sixth-order Diophantine bound for signed Fourier divisors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Real

theorem lower_six {Ω γ : ℝ} (hf : Ω/(2*π) ∈ CoilControl.retained γ 6)
    (pg : 0 < γ) (k : ℤ) (hk : k ≠ 0) :
    γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖ := by
  let q := k.natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr hk
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq
  let x := Ω/(2*π)
  let n := round (q*x)
  have hn : |π*(q*x-n)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round (q*x)) pi_pos.le).trans_eq (by ring)
  have hs := mul_abs_le_abs_sin hn
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne',
    show π*(q*x-n) = π*(q*x) - n*π by ring,
    sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul] at hs
  have low : γ/(q:ℝ)^6 ≤ |q*x-n| := hf q hq n
  have bd : γ/(q:ℝ)^6 ≤ ‖Complex.exp (((2*π*(q*x) : ℝ) : ℂ)*Complex.I) - 1‖ := by
    rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*π*(q*x)/2 = π*(q*x) by ring]
    linarith [div_pos pg (pow_pos pq 6)]
  have eq : (((2*π*(q*x) : ℝ) : ℂ)*Complex.I) = Complex.I * (|k|:ℤ) * Ω := by
    rw [show 2*π*(q*x) = q*Ω by unfold x; field_simp]
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,← Int.natCast_natAbs,Int.cast_natCast]
    ring
  rw [eq,div_le_iff₀ (pow_pos pq 6),mul_comm] at bd
  have cast : (q:ℝ) = |(k:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [cast] at bd
  change γ ≤ _ * ‖divisor Ω |k|‖ at bd
  rcases le_total 0 k with hp|hn
  · rwa [abs_of_nonneg hp] at bd
  · rwa [abs_of_nonpos hn,← divisor_conj,Complex.norm_conj] at bd

end PlasmaLean.Circular.Construction.Flow.RotationSeries
