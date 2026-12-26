/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrameLift

/-! # Angular tests against the dual Fourier coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open CoilControl CoilControl.Newton CoilControl.SmoothBoundary Real
open scoped ComplexConjugate

def dualMode (a : FaceMode → ℂ) (g : FaceMode → ℤ) (k : FaceMode) :=
  Complex.I * (g k : ℂ) * a k / (R k 0 : ℂ)

variable (S : Finset FaceMode) (a : FaceMode → ℂ) {h : Label}

theorem polynomial_test (real : ∀ q, facePoly S a q = (h q : ℂ))
    (g : FaceMode → ℤ) (d : Plane)
    (dx : ∀ q, fderiv ℝ (facePoly S a) q d =
      facePoly S (fun k => Complex.I * (g k:ℂ) * a k) q) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode a g)) d =
      (2*π)^2 * ∑ k ∈ S, (g k:ℝ)^2 * ‖a k‖^2 / R k 0 := by
  let b := fun k => Complex.I * (g k:ℂ) * a k
  have re (q) : (facePoly S b q).re = fderiv ℝ h q d := by
    unfold b
    rw [← dx,← facePoly_real_fderiv]
    simp only [real,Complex.ofReal_re]
  have im (q) : (facePoly S b q).im = 0 := by
    unfold b
    rw [← dx,← facePoly_imag_fderiv]
    simp [real]
  have c (k) : (dualMode a g k * conj (b k)).re = (g k:ℝ)^2 * ‖a k‖^2 / R k 0 := by
    change (b k / (R k 0 : ℂ) * conj (b k)).re = _
    rw [div_mul_eq_mul_div,Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_div,
      Complex.ofReal_re]
    simp [b,mul_pow]
  have pair := cell_face_pair_split S (dualMode a g) b
  rw [Complex.re_sum] at pair
  simp only [re,im,mul_zero,c] at pair
  have z : SmoothBoundary.cell (fun _ => 0) = 0 := by simp [SmoothBoundary.cell]
  rw [z,add_zero] at pair
  exact pair

theorem polynomial_test_fst (real : ∀ q, facePoly S a q = (h q : ℂ)) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode a Prod.fst)) (1,0) =
      (2*π)^2 * ∑ k ∈ S, (k.1:ℝ)^2 * ‖a k‖^2 / R k 0 :=
  polynomial_test S a real Prod.fst _ (facePoly_fst S a)

theorem polynomial_test_snd (real : ∀ q, facePoly S a q = (h q : ℂ)) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode a Prod.snd)) (0,1) =
      (2*π)^2 * ∑ k ∈ S, (k.2:ℝ)^2 * ‖a k‖^2 / R k 0 :=
  polynomial_test S a real Prod.snd _ (facePoly_snd S a)

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
