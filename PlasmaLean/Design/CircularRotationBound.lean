/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationMajor


/-! # Fourier terms on a narrower complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

def term (a : ℤ → ℂ) (k : ℤ) (z : ℂ) := a k * Complex.exp (Complex.I*k*z)

theorem dominated_terms {b A σ : ℝ} {n : ℕ} {a : ℤ → ℂ} (ha : 0 ≤ A)
    (h : ∀ k : ℤ, ‖a k‖ ≤ A * |(k:ℝ)|^n * Real.exp (-(b*|(k:ℝ)|)))
    (p : 0 < σ) (u : σ ≤ 1) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∑' k, M k) ≤ 6*2^n*n.factorial*A/σ^(n+1) ∧
      ∀ k : ℤ, ∀ z : ℂ, |z.im| < b-σ → ‖term a k z‖ ≤ M k := by
  obtain ⟨M,sm,bd,m⟩ := majorant p u n
  refine ⟨fun k => A * M k,sm.mul_left A,?_,?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left bd ha).trans_eq (by ring)
  · intro k z hz
    rw [term,norm_mul]
    refine (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wave_bound hz k)
      (by positivity)) ha).trans (mul_le_mul_of_nonneg_left (m k) ha)

theorem term_deriv (a : ℤ → ℂ) (k : ℤ) (z : ℂ) :
    HasDerivAt (term a k) (term (fun j => a j * (Complex.I*j)) k z) z := by
  convert (((hasDerivAt_id' z).const_mul (Complex.I*k)).cexp.const_mul (a k)) using 1
  · rfl
  unfold term
  ring

theorem term_period (a : ℤ → ℂ) (k : ℤ) (z : ℂ) :
    term a k (z+2*Real.pi) = term a k z := by
  unfold term
  rw [mul_add,Complex.exp_add,show Complex.I*k*(2*π) = (k:ℂ)*(2*π*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
