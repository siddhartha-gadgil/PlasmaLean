/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularAxis
public import PlasmaLean.Design.CircularConstruction

/-! # The field Hessian of a cubic control on the circular axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open Vacuum PolynomialField Real Polynomial Harmonic FourierJet
open Control (addition addition_jets Program)

def radialPath (t r : ℝ) := (1+r) • circle t
theorem radialPathD (t r : ℝ) : HasDerivAt (radialPath t) (circle t) r := by
  simpa only [one_smul] using! ((hasDerivAt_id' r).const_add (1:ℝ)).smul_const (circle t)

theorem radialVerticalD {f : ℝ → Euclid3} {v : Euclid3} {t r : ℝ} (h : HasDerivAt f v r) :
    HasDerivAt (fun x => radial t (f x)) (radial t v) r ∧
    HasDerivAt (fun x => f x 2) (v 2) r := by
  have hc (i : Fin 3) := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h
  exact ⟨((hc 0).const_mul (cos t)).fun_add ((hc 1).const_mul (sin t)),hc 2⟩

def radialPoly (p : Poly) (t : ℝ) := derivative (ray t (eval 0 p))
def verticalPoly (p : Poly) (t : ℝ) := ray t (eval 0 (derivative p))

private theorem path_values (p : Poly) (t r : ℝ) :
    radial t (field p (radialPath t r)) = eval r (radialPoly p t) ∧
    field p (radialPath t r) 2 = eval r (verticalPoly p t) := by
  constructor
  · have hv := (((potential_smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
      r (radialPathD t r)
    have he : value p ∘ radialPath t = fun x => eval x (ray t (eval 0 p)) := funext (ray_value p t)
    rw [he] at hv
    have ht := hv.unique ((ray t (eval 0 p)).hasDerivAt r)
    rw [circle, map_add, map_smul, map_smul, PolynomialField.gradient, PolynomialField.gradient, smul_eq_mul, smul_eq_mul] at ht
    exact ht
  · change value (D (Fin.last 2) p) (radialPath t r) = _
    rw [Dz]
    exact ray_value _ t r

theorem radialPath_jac (p : Poly) (t r : ℝ) :
    radial t (fderiv ℝ (field p) (radialPath t r) (circle t)) =
      eval r (derivative (radialPoly p t)) ∧
    fderiv ℝ (field p) (radialPath t r) (circle t) 2 =
      eval r (derivative (verticalPoly p t)) := by
  have hv := radialVerticalD (t := t) (((smooth p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    r (radialPathD t r))
  exact ⟨hv.1.unique (((radialPoly p t).hasDerivAt r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by exact (path_values p t x).1)) ,
    hv.2.unique (((verticalPoly p t).hasDerivAt r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by exact (path_values p t x).2))⟩

/-- Coefficient form of the second radial field derivative, exposed for
the assembled controls as well as the pure cubic addition. -/
theorem second_radial (p : Poly) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (field p)) (circle t) (circle t) (circle t)
    radial t V = 6 * (ray t (eval 0 p)).coeff 3 ∧
    V 2 = 2 * (ray t (eval 0 (derivative p))).coeff 2 := by
  have h : ContDiff ℝ 1 (fderiv ℝ (field p)) := (smooth p).fderiv_right (by norm_num)
  have hs := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    0 (radialPathD t 0)).clm_apply (hasDerivAt_const (0:ℝ) (circle t))
  rw [map_zero, add_zero] at hs
  obtain ⟨hv, hw⟩ := radialVerticalD (t := t) hs
  have h1 := hv.unique (((derivative (radialPoly p t)).hasDerivAt 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by exact (radialPath_jac p t x).1))
  have h2 := hw.unique (((derivative (verticalPoly p t)).hasDerivAt 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by exact (radialPath_jac p t x).2))
  have he : radialPath t 0 = circle t := by simp [radialPath]
  rw [he,radialPoly,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative,
    coeff_derivative] at h1
  rw [he,verticalPoly,← coeff_zero_eq_eval_zero,coeff_derivative,coeff_derivative] at h2
  exact ⟨h1.trans (by norm_num; ring),h2.trans (by norm_num; ring)⟩

/-- The radial and vertical components of the second radial derivative
are precisely twice the two prescribed amplitudes. -/
theorem cubic_radial (a : Program) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (field (addition 2 a))) (circle t) (circle t) (circle t)
    radial t V = 2*a.amp false t ∧ V 2 = 2*a.amp true t := by
  let p := addition 2 a
  obtain ⟨_,hr,hz⟩ := addition_jets 2 a t
  obtain ⟨h1,h2⟩ := second_radial p t
  rw [hr _ le_rfl] at h1
  rw [hz _ le_rfl] at h2
  exact ⟨h1.trans (by norm_num; ring),h2.trans (by norm_num)⟩

private theorem coordinates {t : ℝ} {v : Euclid3} (hr : radial t v = 0)
    (ht : -sin t * v 0 + cos t * v 1 = 0) (hz : v 2 = 0) : v = 0 := by
  unfold radial at hr
  ext i
  fin_cases i <;> simp [hz]
  · linear_combination cos t * hr - sin t * ht - v 0 * sin_sq_add_cos_sq t
  · linear_combination sin t * hr + cos t * ht - v 1 * sin_sq_add_cos_sq t

private theorem vanish {p : Poly} (hh : Construction.Higher p) (t : ℝ) :
    field p (circle t) = 0 := by
  have hv := (((potential_smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    t (circle_deriv t)
  have he : value p ∘ circle = fun _ => (0:ℝ) := funext fun a =>
    (circle_value p a).trans ((hh a).1 0 (by norm_num))
  rw [he] at hv
  have ht := hv.unique (hasDerivAt_const t (0:ℝ))
  have hr := (circle_dR p t).trans ((hh t).1 1 (by norm_num))
  apply coordinates (t := t)
  · unfold radial
    rw [← PolynomialField.gradient, ← PolynomialField.gradient, ← smul_eq_mul, ← smul_eq_mul,
      ← map_smul, ← map_smul, ← map_add]
    exact hr
  · rw [tangent, map_add, map_smul, map_smul, PolynomialField.gradient, PolynomialField.gradient,
      smul_eq_mul, smul_eq_mul] at ht
    exact ht
  · change value (D (Fin.last 2) p) (circle t) = 0
    rw [Dz, circle_value]
    exact (hh t).2 0 (by norm_num)

theorem derivative_vanish (t : ℝ) (A : Euclid3 →L[ℝ] Euclid3)
    (div : divOp A = 0) (curl : curlOp A = 0) (tan : A (tangent t) = 0)
    (hr : radial t (A (circle t)) = 0) (hz : A (circle t) 2 = 0) : A = 0 := by
  have h := (curlOp_eq_zero_iff A).mp curl
  have ht (i : Fin 3) : -sin t * A (coordVec 0) i + cos t * A (coordVec 1) i = 0 := by
    simpa [tangent] using congrArg (fun u : Euclid3 => u i) tan
  have hc : A (circle t) = 0 := by
    apply coordinates hr _ hz
    simp only [circle, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h 1 0]
    have h0 := ht 0
    have h1 := ht 1
    rw [h 1 0] at h1
    linear_combination cos t * h0 + sin t * h1
  have zero (i : Fin 3) : A (coordVec i) = 0 := by
    have h0 (j : Fin 3) : cos t * A (coordVec 0) j + sin t * A (coordVec 1) j = 0 := by
      simpa [circle] using congrArg (fun u : Euclid3 => u j) hc
    have a0 (j : Fin 3) : A (coordVec 0) j = 0 := by
      linear_combination cos t * h0 j - sin t * ht j - A (coordVec 0) j * sin_sq_add_cos_sq t
    have a1 (j : Fin 3) : A (coordVec 1) j = 0 := by
      linear_combination sin t * h0 j + cos t * ht j - A (coordVec 1) j * sin_sq_add_cos_sq t
    ext j
    rw [PiLp.zero_apply, h j i]
    fin_cases j
    · exact a0 i
    · exact a1 i
    · rw [divOp_apply,a0,a1,zero_add,zero_add] at div
      fin_cases i
      · rw [h]; exact a0 2
      · rw [h]; exact a1 2
      · exact div
  apply ContinuousLinearMap.ext
  intro v
  have e : v = ∑ i : Fin 3, v i • coordVec i := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three,coordVec]
  rw [e,map_sum]
  simp [zero]

/-- Any harmonic addition with vanishing low traces preserves the full
field and its first derivative on the axis. -/
theorem higher_zero {p : Poly} (hh : IsHarmonic p) (hp : Construction.Higher p) (t : ℝ) :
    field p (circle t) = 0 ∧ fderiv ℝ (field p) (circle t) = 0 := by
  have hv := vacuum p hh
  have he : radialPath t 0 = circle t := by simp [radialPath]
  obtain ⟨hr,hz⟩ := radialPath_jac p t 0
  rw [he, radialPoly, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative,
    (hp t).1 _ le_rfl, zero_mul, zero_mul] at hr
  rw [he, verticalPoly, ← coeff_zero_eq_eval_zero, coeff_derivative,
    (hp t).2 _ le_rfl, zero_mul] at hz
  have ht := (((smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    t (circle_deriv t)
  rw [show field p ∘ circle = fun _ => (0:Euclid3) from funext (vanish hp)] at ht
  exact ⟨vanish hp t,derivative_vanish t _ (hv.div_eq_zero _ trivial)
    (hv.curl_eq_zero _ trivial) (ht.unique (hasDerivAt_const t (0:Euclid3))) hr hz⟩

/-- In particular, the first change in a cubic potential's field is quadratic. -/
theorem cubic_zero (a : Program) (t : ℝ) :
    field (addition 2 a) (circle t) = 0 ∧ fderiv ℝ (field (addition 2 a)) (circle t) = 0 :=
  higher_zero (addition_jets 2 a t).1 (Construction.high_addition _ le_rfl a) t

end PlasmaLean.Circular.Axis
