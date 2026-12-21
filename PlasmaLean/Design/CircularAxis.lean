/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularVacuum
public import PlasmaLean.Theory.Circular.Seed
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # A circular axis of the polynomial vacuum seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open PolynomialField Harmonic Vacuum Design.RationalStellarator Polynomial Real FourierJet

/-- The unit magnetic axis with toroidal angle t. -/
def circle (t : ℝ) : Euclid3 := cos t • coordVec 0 + sin t • coordVec 1

/-- Positive unit tangent to the axis. -/
def tangent (t : ℝ) : Euclid3 := (-sin t) • coordVec 0 + cos t • coordVec 1

/-- The target field, including the topological period term. -/
def target (p : Poly) : Euclid3 → Euclid3 := (2 : ℝ) • toroidal + field p

/-- Differentiation with respect to angle along the circle. -/
theorem circle_deriv (t : ℝ) : HasDerivAt circle (tangent t) t :=
  ((hasDerivAt_cos t).smul_const (coordVec 0)).add
    ((hasDerivAt_sin t).smul_const (coordVec 1))

private theorem ray_plane (f : Plane ℝ) (t r : ℝ) :
    eval r (ray t f) = MvPolynomial.eval
      (fun j => ((1+r) • circle t : Euclid3) j.castSucc) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ray]
  | add p q hp hq => rw [map_add, eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, hp, map_mul, MvPolynomial.eval_X]
    fin_cases i <;> simp [ray, MvPolynomial.eval₂Hom_X', circle, coordVec, mul_comm]

/-- The formal radial polynomial agrees with the Euclidean potential along every ray. -/
theorem ray_value (p : Poly) (t r : ℝ) :
    value p ((1+r) • circle t) = eval r (ray t (eval 0 p)) := by
  rw [ray_plane, value]
  have he : ((1+r) • circle t : Euclid3) (Fin.last 2) = 0 := by
    simp [circle, coordVec]
  rw [he]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_zero]

/-- The planar trace at the unit circle. -/
theorem circle_value (p : Poly) (t : ℝ) :
    value p (circle t) = (ray t (eval 0 p)).coeff 0 := by
  simpa [coeff_zero_eq_eval_zero] using ray_value p t 0

/-- Euclidean radial derivative as the first Taylor coefficient. -/
theorem circle_dR (p : Poly) (t : ℝ) :
    fderiv ℝ (value p) (circle t) (circle t) = (ray t (eval 0 p)).coeff 1 := by
  have hr := ((hasDerivAt_id' (0 : ℝ)).const_add (1:ℝ)).smul_const (circle t)
  have hv := (((potential_smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hr
  have he : (value p ∘ fun x : ℝ => (1+x) • circle t) =
      fun r => eval r (ray t (eval 0 p)) := funext (ray_value p t)
  rw [he] at hv
  have ht := hv.unique ((ray t (eval 0 p)).hasDerivAt 0)
  simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using ht

/-- Both transverse components vanish, while the angular correction is −cos t. -/
theorem correction {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    field p (circle t) = (-cos t) • tangent t := by
  have h := hp t
  have hv := (((potential_smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    t (circle_deriv t)
  have he : value p ∘ circle = fun a => -sin a := funext fun a =>
    (circle_value p a).trans (hp a).1
  rw [he] at hv
  have ht := hv.unique (hasDerivAt_sin t).neg
  have hr := (circle_dR p t).trans h.2.1
  have hz : field p (circle t) 2 = 0 := by
    change value (D (Fin.last 2) p) (circle t) = 0
    rw [Dz, circle_value, h.2.2.2.1]
  rw [tangent, map_add, map_smul, map_smul, gradient, gradient, smul_eq_mul, smul_eq_mul] at ht
  have hr' : cos t * field p (circle t) 0 + sin t * field p (circle t) 1 = 0 := by
    rw [← gradient, ← gradient, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
      ← map_add]
    exact hr
  have hc := sin_sq_add_cos_sq t
  ext i
  fin_cases i <;> simp [tangent, coordVec, hz]
  · linear_combination cos t * hr' - sin t * ht - field p (circle t) 0 * hc
  · linear_combination sin t * hr' + cos t * ht - field p (circle t) 1 * hc

/-- The circle stays inside the vacuum domain. -/
theorem circle_mem (t : ℝ) : circle t ∈ domain := by
  change 0 < r2 (circle t)
  simp [r2, circle, coordVec, cos_sq_add_sin_sq]

/-- The prescribed field along the circular axis. -/
theorem axis_field {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    target p (circle t) = (2-cos t) • tangent t := by
  have he : toroidal (circle t) = tangent t := by
    ext i
    fin_cases i <;> simp [toroidal, winv, r2, circle, coordVec, tangent, cos_sq_add_sin_sq]
  change (2:ℝ) • toroidal (circle t) + field p (circle t) = _
  rw [he, correction hp, ← add_smul, sub_eq_add_neg]

/-- The strength of the prescribed field along the circle in the Euclidean norm. -/
theorem axis_strength {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    ‖target p (circle t)‖ = 2-cos t := by
  have h : ‖tangent t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, tangent, coordVec, sin_sq_add_cos_sq]
  have ht : ‖tangent t‖ = 1 := by nlinarith [norm_nonneg (tangent t)]
  rw [axis_field hp, norm_smul, Real.norm_eq_abs, ht, mul_one, abs_of_nonneg]
  linarith [cos_le_one t]

/-- The axis is a periodic orbit of the field normalized to unit speed. -/
theorem orbit {p : Poly} (hp : Seed.Fits p) :
    Function.Periodic circle (2*π) ∧
      ∀ t, HasDerivAt circle (‖target p (circle t)‖⁻¹ • target p (circle t)) t := by
  constructor
  · intro t
    simp [circle]
  · intro t
    have hn : 2-cos t ≠ 0 := by linarith [cos_le_one t]
    rw [axis_strength hp, axis_field hp, inv_smul_smul₀ hn]
    exact circle_deriv t

/-- Radial component of a Cartesian vector at angle t. -/
def radial (t : ℝ) (v : Euclid3) := cos t * v 0 + sin t * v 1

private theorem along_ray (p : Poly) (t r : ℝ) :
    radial t (field p ((1+r) • circle t)) = eval r (derivative (ray t (eval 0 p))) := by
  have hr := ((hasDerivAt_id' r).const_add (1:ℝ)).smul_const (circle t)
  have hv := (((potential_smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r hr
  have he : (value p ∘ fun x : ℝ => (1+x) • circle t) =
      fun x => eval x (ray t (eval 0 p)) := funext (ray_value p t)
  rw [he] at hv
  have ht := hv.unique ((ray t (eval 0 p)).hasDerivAt r)
  rw [one_smul, circle, map_add, map_smul, map_smul, gradient, gradient,
    smul_eq_mul, smul_eq_mul] at ht
  exact ht

private theorem component (p : Poly) (x : Euclid3) (i : Fin 3) :
    HasFDerivAt (value (D i p))
      ((EuclideanSpace.proj i).comp (fderiv ℝ (field p) x)) x :=
  (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp x
    ((smooth p).differentiable (by simp) x).hasFDerivAt

/-- The radial-radial entry of the potential Hessian along the axis. -/
theorem dRR {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    radial t (fderiv ℝ (field p) (circle t) (circle t)) =
      -sin t/2 - (5/2)*(2-cos t)*sin (6*t) := by
  have hr := ((hasDerivAt_id' (0:ℝ)).const_add (1:ℝ)).smul_const (circle t)
  simp only [one_smul] at hr
  have hd (i : Fin 3) := (component p _ i).comp_hasDerivAt 0 hr
  have hs := ((hd 0).const_mul (cos t)).add ((hd 1).const_mul (sin t))
  have he : (fun r => cos t * (value (D 0 p) ∘ fun x : ℝ => (1+x) • circle t) r) +
      (fun r => sin t * (value (D 1 p) ∘ fun x : ℝ => (1+x) • circle t) r) =
      fun r => eval r (derivative (ray t (eval 0 p))) := funext (along_ray p t)
  rw [he] at hs
  have ht := hs.unique ((derivative (ray t (eval 0 p))).hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative, (hp t).2.2.1] at ht
  rw [add_zero, one_smul] at ht
  exact ht.trans (by push_cast; ring)

/-- The vertical-radial entry of the potential Hessian along the axis. -/
theorem dZR {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    fderiv ℝ (field p) (circle t) (circle t) 2 = (5/2)*(2-cos t)*cos (6*t) := by
  have h := (circle_dR (derivative p) t).trans (hp t).2.2.2.2
  rw [← Dz, (component p (circle t) (Fin.last 2)).fderiv] at h
  exact h

private theorem tangent_deriv (t : ℝ) : HasDerivAt tangent (-circle t) t := by
  have h := ((hasDerivAt_sin t).neg.smul_const (coordVec 0)).add
    ((hasDerivAt_cos t).smul_const (coordVec 1))
  rw [circle, neg_add, ← neg_smul, ← neg_smul]
  exact h

private theorem tangent_change {p : Poly} (hp : Seed.Fits p) (t : ℝ) :
    fderiv ℝ (field p) (circle t) (tangent t) =
      sin t • tangent t + cos t • circle t := by
  have h := (((smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    t (circle_deriv t)
  have e : field p ∘ circle = fun t => (-cos t) • tangent t := funext (correction hp)
  rw [e] at h
  simpa [add_comm] using h.unique ((hasDerivAt_cos t).neg.smul (tangent_deriv t))

private theorem trace (t : ℝ) (L : Euclid3 →L[ℝ] Euclid3) :
    radial t (L (circle t)) +
      (-sin t * L (tangent t) 0 + cos t * L (tangent t) 1) +
      L (coordVec 2) 2 = divOp L := by
  simp only [radial, tangent, circle, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, divOp_apply]
  linear_combination (L (coordVec 0) 0 + L (coordVec 1) 1) * sin_sq_add_cos_sq t

/-- The vertical-vertical entry follows from the Euclidean divergence and
the angular variation of the field, including the turning frame. -/
theorem dZZ {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    fderiv ℝ (field p) (circle t) (coordVec 2) 2 =
      -sin t/2 + (5/2)*(2-cos t)*sin (6*t) := by
  have h := (trace t (fderiv ℝ (field p) (circle t))).trans
    ((vacuum p hh).div_eq_zero _ trivial)
  rw [dRR hp, tangent_change hp] at h
  have e : -sin t * (sin t • tangent t + cos t • circle t) 0 +
      cos t * (sin t • tangent t + cos t • circle t) 1 = sin t := by
    simp [tangent, circle, coordVec]
    linear_combination sin t * sin_sq_add_cos_sq t
  rw [e] at h
  linarith

/-- The radial-vertical entry equals the vertical-radial entry by zero curl. -/
theorem dRZ {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    radial t (fderiv ℝ (field p) (circle t) (coordVec 2)) = (5/2)*(2-cos t)*cos (6*t) := by
  have h := (curlOp_eq_zero_iff _).mp ((vacuum p hh).curl_eq_zero (circle t) trivial)
  rw [← dZR hp, radial, h 0 2, h 1 2]
  simp only [circle, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- One vacuum field has the circular orbit with the target strength and all seed jets. -/
theorem exists_axis : ∃ p : Poly, IsHarmonic p ∧ Seed.Fits p ∧
    VacuumField domain (target p) ∧ Function.Periodic circle (2*π) ∧
    ∀ t, circle t ∈ domain ∧ ‖target p (circle t)‖ = 2-cos t ∧
      HasDerivAt circle (‖target p (circle t)‖⁻¹ • target p (circle t)) t := by
  obtain ⟨p, hh, hp⟩ := Seed.seed
  exact ⟨p, hh, hp, PolynomialField.toroidal_vacuum 2 p hh, (orbit hp).1,
    fun t => ⟨circle_mem t, axis_strength hp t, (orbit hp).2 t⟩⟩

end PlasmaLean.Circular.Axis
