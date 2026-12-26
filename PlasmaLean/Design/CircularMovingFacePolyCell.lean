/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDualCoercivity

/-! # Real angular cell pairings from complex Fourier polynomials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Newton
open scoped ComplexConjugate

theorem cell_faceMean {F : AnglePoint → ℂ} (c : Continuous F) :
    cell (fun z => (F z).re) = (2*π)^2 * (faceMean F).re := by
  have e (x : ℝ) : (∫ y in (0:ℝ)..2*π, (F (x,y)).re) =
      (∫ y in (0:ℝ)..2*π, F (x,y)).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      ((show Continuous (fun y : ℝ => F (x,y)) by fun_prop).intervalIntegrable ..)
  have h : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, F (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact c
  have g : (∫ x in (0:ℝ)..2*π, (∫ y in (0:ℝ)..2*π, F (x,y)).re) =
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, F (x,y)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (h.intervalIntegrable ..)
  unfold cell faceMean
  simp_rw [e,g]
  rw [show ((2*(π:ℂ))⁻¹)^2 = (((2*π)⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp

variable (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ)

theorem facePoly_cont : Continuous (facePoly S a) := by
  unfold facePoly faceWave wave embedPoint
  fun_prop

theorem cell_face_pair :
    cell (fun z => (facePoly S a z).re * (facePoly S b z).re +
      (facePoly S a z).im * (facePoly S b z).im) =
      (2*π)^2 * ∑ k ∈ S, (a k * conj (b k)).re := by
  have h := cell_faceMean (F := fun z => facePoly S a z * conj (facePoly S b z))
    ((facePoly_cont S a).mul (facePoly_cont S b).star)
  rw [face_pair,Complex.re_sum] at h
  simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] using h

theorem cell_face_pair_split :
    cell (fun z => (facePoly S a z).re * (facePoly S b z).re) +
      cell (fun z => (facePoly S a z).im * (facePoly S b z).im) =
      (2*π)^2 * (∑ k ∈ S, a k * conj (b k)).re := by
  have c : Continuous (fun z => (facePoly S a z).re * (facePoly S b z).re) :=
    (Complex.continuous_re.comp (facePoly_cont S a)).mul
      (Complex.continuous_re.comp (facePoly_cont S b))
  have d : Continuous (fun z => (facePoly S a z).im * (facePoly S b z).im) :=
    (Complex.continuous_im.comp (facePoly_cont S a)).mul
      (Complex.continuous_im.comp (facePoly_cont S b))
  rw [Complex.re_sum,← cell_face_pair,cell_eq c,cell_eq d]
  exact ((cell_eq (c.add d)).trans (integral_add (cell_integrable c) (cell_integrable d))).symm

theorem cell_face_parseval :
    cell (fun z => (facePoly S a z).re ^ 2 + (facePoly S a z).im ^ 2) =
      (2*π)^2 * ∑ k ∈ S, ‖a k‖^2 := by
  have h := cell_faceMean (F := fun z => ((‖facePoly S a z‖^2:ℝ):ℂ))
    (Complex.continuous_ofReal.comp ((facePoly_cont S a).norm.pow 2))
  rw [← face_parseval]
  have eq (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simpa only [faceCost,Complex.ofReal_re,eq] using h

theorem cell_face_parseval_split :
    cell (fun z => (facePoly S a z).re ^ 2) + cell (fun z => (facePoly S a z).im ^ 2) =
      (2*π)^2 * ∑ k ∈ S, ‖a k‖^2 := by
  have c : Continuous (fun z => (facePoly S a z).re ^ 2) := (Complex.continuous_re.comp (facePoly_cont S a)).pow 2
  have d : Continuous (fun z => (facePoly S a z).im ^ 2) := (Complex.continuous_im.comp (facePoly_cont S a)).pow 2
  rw [← cell_face_parseval,cell_eq c,cell_eq d]
  exact ((cell_eq (c.add d)).trans (integral_add (cell_integrable c) (cell_integrable d))).symm

end PlasmaLean.Circular.CoilControl.SmoothBoundary
