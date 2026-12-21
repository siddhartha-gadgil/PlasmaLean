/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeApproximation
public import PlasmaLean.Design.CircularHighDecay


/-! # Holomorphic extensions of paired real Fourier modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real
open scoped ComplexConjugate

def harmonicTerm (a : ℂ) (n : ℕ) (z : ℂ) :=
  (a*Complex.exp (n*z*Complex.I) + conj a*Complex.exp (-(n*z*Complex.I)))/2

def nextCoeff (a : ℂ) (n : ℕ) := a*n*Complex.I

theorem harmonicTerm_deriv (a : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (harmonicTerm a n) (harmonicTerm (nextCoeff a n) n z) z := by
  have e := ((hasDerivAt_id' z).const_mul (n:ℂ)).mul_const Complex.I
  have d := ((e.cexp.const_mul a).add (e.neg.cexp.const_mul (conj a))).div_const 2
  convert d using 1
  · rfl
  simp [harmonicTerm,nextCoeff]
  ring

theorem harmonicTerm_real (a : ℂ) (n : ℕ) (t : ℝ) :
    harmonicTerm a n t = ((a*CircleEquation.wave n t).re : ℂ) := by
  rw [Complex.re_eq_add_conj]
  simp [harmonicTerm,CircleEquation.wave,← Complex.exp_conj]

theorem harmonicTerm_per (a : ℂ) (n : ℕ) : Function.Periodic (harmonicTerm a n) (2*π) := by
  intro z
  have h : (n:ℂ)*(z+2*π)*Complex.I = n*z*Complex.I+n*(2*π*Complex.I) := by ring
  unfold harmonicTerm
  rw [h,neg_add,Complex.exp_add,Complex.exp_add,Complex.exp_neg ((n:ℂ)*(2*π*Complex.I)),
    Complex.exp_nat_mul_two_pi_mul_I,inv_one,mul_one,mul_one]

theorem harmonicTerm_bound (a : ℂ) (n : ℕ) (z : ℂ) (hz : (n:ℝ)*|z.im| ≤ 32) :
    ‖harmonicTerm a n z‖ ≤ ‖a‖*Real.exp 32 := by
  unfold harmonicTerm
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by simp]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_exp,Complex.norm_exp,mul_two]
  have b := abs_le.mp (show |(n:ℝ)*z.im| ≤ 32 by simpa [abs_mul] using hz)
  simp only [Complex.neg_re,Complex.mul_I_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,add_zero,neg_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b.2) (norm_nonneg _))

theorem nextCoeff_norm (a : ℂ) (n : ℕ) : ‖nextCoeff a n‖ = ‖a‖*(n:ℝ) := by
  simp [nextCoeff]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
