/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealTrials

/-! # Uniform bounds for angular Fourier waves at every derivative order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

open Frequency

/-- Each angular Fourier mode is smooth of arbitrary finite or infinite order. -/
theorem faceWave_smooth (k : FaceMode) {n : WithTop ℕ∞} : ContDiff ℝ n (faceWave k) := by
  unfold faceWave wave embedPoint
  simp only [phaseK_apply,← Complex.ofRealCLM_apply]
  fun_prop

/-- The first derivative is a fixed covector times the mode itself. -/
theorem faceWave_factor (k : FaceMode) :
    fderiv ℝ (faceWave k) = fun q => faceWave k q • fderiv ℝ (faceWave k) 0 := by
  funext q
  apply ContinuousLinearMap.ext
  intro u
  rw [faceWave_deriv,smul_apply,faceWave_deriv,smul_eq_mul]
  have z : faceWave k 0 = 1 := by simp [faceWave,wave,phaseK_apply,embedPoint]
  rw [z,mul_one,mul_comm]

/-- The sum of the two absolute frequencies controls the phase in the product norm. -/
theorem faceWave_first_bound (k : FaceMode) (q : Plane) :
    ‖fderiv ℝ (faceWave k) q‖ ≤ R k 0 := by
  apply (fderiv ℝ (faceWave k) q).opNorm_le_bound (zero_le_one.trans (one_le k 0))
  intro u
  rw [faceWave_deriv,norm_mul,faceWave_norm,mul_one,norm_mul,Complex.norm_I,one_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_intCast,Complex.norm_real,R,Prod.fst_zero,Prod.snd_zero,
    Int.cast_zero,sub_zero]
  refine (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le u) (abs_nonneg (k.1 : ℝ)))
    (mul_le_mul_of_nonneg_left (norm_snd_le u) (abs_nonneg (k.2 : ℝ)))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Order n derivatives of a wave grow at most as the n-th power of its mode weight,
uniformly throughout the angular plane. -/
theorem faceWave_bound (k : FaceMode) (n : ℕ) (q : Plane) :
    ‖iteratedFDeriv ℝ n (faceWave k) q‖ ≤ (R k 0)^n := by
  have p := zero_lt_one.trans_le (one_le k 0)
  induction n with
  | zero => rw [norm_iteratedFDeriv_zero,faceWave_norm,pow_zero]
  | succ n ih =>
    have c : ContDiffAt ℝ n (faceWave k) q := (faceWave_smooth k).contDiffAt
    rw [← norm_iteratedFDeriv_fderiv,faceWave_factor,iteratedFDeriv_smul_const_apply c]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    change ‖iteratedFDeriv ℝ n (faceWave k) q v • fderiv ℝ (faceWave k) 0‖ ≤ _
    rw [norm_smul,pow_succ,mul_right_comm _ (R k 0)]
    apply mul_le_mul _ (faceWave_first_bound k 0) (norm_nonneg _) (by positivity)
    exact ((iteratedFDeriv ℝ n (faceWave k) q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))

/-- A scalar Fourier coefficient contributes its norm times the mode weight
to the derivative majorant for a Fourier series. -/
theorem faceWave_mul_bound (a : ℂ) (k : FaceMode) (n : ℕ) (q : Plane) :
    ‖iteratedFDeriv ℝ n (fun p => a * faceWave k p) q‖ ≤ ‖a‖ * (R k 0)^n := by
  have p := zero_lt_one.trans_le (one_le k 0)
  have c : ContDiffAt ℝ n (faceWave k) q := (faceWave_smooth k).contDiffAt
  change ‖iteratedFDeriv ℝ n (a • faceWave k) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply c]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  change ‖a • iteratedFDeriv ℝ n (faceWave k) q v‖ ≤ _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((iteratedFDeriv ℝ n (faceWave k) q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (faceWave_bound k n q) (by positivity))) (norm_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist
