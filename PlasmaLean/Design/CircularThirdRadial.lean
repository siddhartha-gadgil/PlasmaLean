/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAssembled

/-! # Third radial derivatives for the quartic and quintic controls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Vacuum PolynomialField Real Polynomial Harmonic FourierJet
open Control (fourth fourth_jets addition addition_jets Program)

/-- The quartic and quintic part of the control potential. -/
def Control.tail (k : ℝ) (b : Program) : Poly := fourth k + addition 4 b

namespace PolynomialField

private theorem value_regular (q : Poly) (n : WithTop ℕ∞) : ContDiff ℝ n (value q) := by
  have proj (j : Fin 3) : ContDiff ℝ n (fun x : Euclid3 => x j) :=
    (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using MvPolynomial.induction_on with
    | C x =>
      rw [show value (C (MvPolynomial.C x)) = fun _ => x by
        funext; simp [value,eval₂_C]]
      exact contDiff_const
    | add a b ha hb =>
      rw [show value (C (a+b)) = fun x => value (C a) x + value (C b) x by
        funext; simp [value,eval₂_C]]
      exact ha.add hb
    | mul_X a j ha =>
      rw [show value (C (a*MvPolynomial.X j)) = fun x => value (C a) x * x j.castSucc by
        funext; simp [value,eval₂_C]]
      exact ha.mul (proj _)
  | add a b ha hb =>
    rw [show value (a+b) = fun x => value a x + value b x by funext; simp [value,eval₂_add]]
    exact ha.add hb
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc]
    rw [show value (C a * X^m * X) = fun x => value (C a * X^m) x * x (Fin.last 2) by
      funext; simp [value,eval₂_mul]]
    exact ih.mul (proj _)

/-- The field of any polynomial potential is smooth to arbitrary order. -/
theorem field_regular (q : Poly) (n : WithTop ℕ∞) : ContDiff ℝ n (field q) :=
  (contDiff_piLp 2).mpr fun i => value_regular (D i q) n

theorem smooth_three (q : Poly) : ContDiff ℝ 3 (field q) := field_regular q _

end PolynomialField

namespace Axis

theorem tail_harmonic (k : ℝ) (b : Program) : IsHarmonic (Control.tail k b) :=
  Construction.harmonic_add (fourth_jets k 0).1 (addition_jets 4 b 0).1

theorem tail_zero (k : ℝ) (b : Program) (t : ℝ) :
    field (Control.tail k b) (circle t) = 0 ∧ fderiv ℝ (field (Control.tail k b)) (circle t) = 0 :=
  higher_zero (tail_harmonic k b)
    (higher_add (Construction.high_fourth k) (Construction.high_addition 4 (by norm_num) b)) t

theorem tail_second (k : ℝ) (b : Program) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (field (Control.tail k b))) (circle t) (circle t) (circle t)
    radial t V = 0 ∧ V 2 = 0 := by
  obtain ⟨r,z⟩ := second_radial (Control.tail k b) t
  obtain ⟨_,kr,kz⟩ := fourth_jets k t
  obtain ⟨_,br,bz⟩ := addition_jets 4 b t
  refine ⟨r.trans ?_,z.trans ?_⟩
  · rw [Control.tail,eval_add,map_add,coeff_add,kr 3 (by norm_num),br 3 (by norm_num)]
    norm_num
  · rw [Control.tail,map_add,eval_add,map_add,coeff_add,kz 2 (by norm_num),bz 2 (by norm_num)]
    norm_num

private theorem radialPath_hessian (p : Poly) (t r : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (field p)) (radialPath t r) (circle t) (circle t)
    radial t V = eval r (derivative (derivative (radialPoly p t))) ∧
    V 2 = eval r (derivative (derivative (verticalPoly p t))) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (field p)) := (smooth p).fderiv_right (by norm_num)
  have hs := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    r (radialPathD t r)).clm_apply (hasDerivAt_const r (circle t))
  rw [map_zero, add_zero] at hs
  obtain ⟨hv, hw⟩ := radialVerticalD (t := t) hs
  exact ⟨hv.unique (((derivative (radialPoly p t)).hasDerivAt r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by exact (radialPath_jac p t x).1)),
    hw.unique (((derivative (verticalPoly p t)).hasDerivAt r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by exact (radialPath_jac p t x).2))⟩

/-- Extract third radial derivatives from the two planar Cauchy polynomials. -/
theorem third_radial (p : Poly) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (fderiv ℝ (field p))) (circle t) (circle t) (circle t) (circle t)
    radial t V = 24 * (ray t (eval 0 p)).coeff 4 ∧
    V 2 = 6 * (ray t (eval 0 (derivative p))).coeff 3 := by
  have h : ContDiff ℝ 2 (fderiv ℝ (field p)) := (smooth_three p).fderiv_right (by norm_num)
  have hh : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (field p))) := h.fderiv_right (by norm_num)
  have hc := hasDerivAt_const (0:ℝ) (circle t)
  have hs := (((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    0 (radialPathD t 0)).clm_apply hc).clm_apply hc
  simp only [map_zero, add_zero] at hs
  obtain ⟨hv, hw⟩ := radialVerticalD (t := t) hs
  have h1 := hv.unique (((derivative (derivative (radialPoly p t))).hasDerivAt 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by exact (radialPath_hessian p t x).1))
  have h2 := hw.unique (((derivative (derivative (verticalPoly p t))).hasDerivAt 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by exact (radialPath_hessian p t x).2))
  have he : radialPath t 0 = circle t := by simp [radialPath]
  rw [he,radialPoly,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative,
    coeff_derivative,coeff_derivative] at h1
  rw [he,verticalPoly,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative,
    coeff_derivative] at h2
  exact ⟨h1.trans (by norm_num; ring),h2.trans (by norm_num; ring)⟩

/-- The quartic control alone sets the third radial variation. -/
theorem tail_radial (k : ℝ) (b : Program) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (fderiv ℝ (field (Control.tail k b))))
      (circle t) (circle t) (circle t) (circle t)
    radial t V = 24*k*(2-cos t)^2*sin (12*t) ∧ V 2 = -24*k*(2-cos t)^2*cos (12*t) := by
  obtain ⟨r,z⟩ := third_radial (Control.tail k b) t
  obtain ⟨_,kr,kz⟩ := fourth_jets k t
  obtain ⟨_,br,bz⟩ := addition_jets 4 b t
  refine ⟨r.trans ?_,z.trans ?_⟩
  · rw [Control.tail,eval_add,map_add,coeff_add,kr 4 le_rfl,br 4 (by norm_num)]
    norm_num
    ring
  · rw [Control.tail,map_add,eval_add,map_add,coeff_add,kz 3 le_rfl,bz 3 (by norm_num)]
    norm_num
    ring

end Axis
end PlasmaLean.Circular
