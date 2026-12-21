/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAxis
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Strength and length variations on a circular vacuum axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open PolynomialField Harmonic Vacuum Design.RationalStellarator Real
open scoped RealInnerProductSpace

variable {p : Poly}

private theorem norm_deriv {f : ℝ → Euclid3} {w : Euclid3}
    (h : HasDerivAt f w 0) (hn : 0 < ‖f 0‖) :
    HasDerivAt (fun r => ‖f r‖) (⟪f 0,w⟫ / ‖f 0‖) 0 := by
  have hs := h.norm_sq.sqrt (by positivity)
  simp only [sqrt_sq (norm_nonneg _)] at hs
  convert hs using 1
  field_simp

private theorem symmetric {L : Euclid3 →L[ℝ] Euclid3} (h : curlOp L = 0)
    (t x y : ℝ) :
    ⟪tangent t,L (x • circle t + y • coordVec 2)⟫ =
      ⟪x • circle t + y • coordVec 2, L (tangent t)⟫ := by
  have e := (curlOp_eq_zero_iff L).mp h
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Pi.star_apply, star_trivial, tangent, circle, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e 0 1,e 0 2,e 1 2]
  simp [coordVec]
  ring

/-- Tangential derivative of the total vacuum target in Cartesian coordinates. -/
theorem target_tangent (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    fderiv ℝ (target p) (circle t) (tangent t) =
      sin t • tangent t + (2 - cos t) • (-circle t) := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have h := (vac.differentiableAt (circle_mem t)).hasFDerivAt.comp_hasDerivAt t (circle_deriv t)
  have e : target p ∘ circle = fun s => (2-cos s) • tangent s := funext (axis_field hp)
  have d : HasDerivAt tangent (-circle t) t := by
    have H := ((hasDerivAt_sin t).neg.smul_const (coordVec 0)).add
      ((hasDerivAt_cos t).smul_const (coordVec 1))
    rw [circle, neg_add, ← neg_smul, ← neg_smul]
    exact H
  rw [e] at h
  simpa [add_comm] using h.unique (((hasDerivAt_cos t).const_sub 2).smul d)

/-- Displacing a point radially and vertically gives the indicated
strength derivative in the actual Euclidean vacuum target. -/
theorem strength_variation (hh : IsHarmonic p) (hp : Seed.Fits p)
    {t x y : ℝ} {point : ℝ → Euclid3} (h0 : point 0 = circle t)
    (hd : HasDerivAt point (x • circle t + y • coordVec 2) 0) :
    HasDerivAt (fun ε => ‖target p (point ε)‖) (-(2-cos t)*x) 0 := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have hm : point 0 ∈ domain := h0.symm ▸ circle_mem t
  have h := (vac.differentiableAt hm).hasFDerivAt.comp_hasDerivAt 0 hd
  have ht : 0 < 2 - cos t := by linarith [cos_le_one t]
  have hs := norm_deriv h (by simpa [Function.comp_apply,h0,axis_strength hp] using ht)
  simp only [Function.comp_apply,h0,axis_strength hp] at hs
  convert hs using 1
  rw [axis_field hp, real_inner_smul_left,
    symmetric (vac.curl_eq_zero (circle t) (circle_mem t)), target_tangent hh hp]
  field_simp
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    circle,tangent,coordVec]
  linear_combination x*(2-cos t) * sin_sq_add_cos_sq t

/-- Length-density differentiation in cylindrical coordinates. At the
axis the derivatives of the two transverse slopes contribute zero. -/
theorem length_variation {t x u v : ℝ} {velocity : ℝ → Euclid3} (h0 : velocity 0 = tangent t)
    (hd : HasDerivAt velocity (x • tangent t + u • circle t + v • coordVec 2) 0) :
    HasDerivAt (fun ε => ‖velocity ε‖) x 0 := by
  have h : ‖tangent t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, tangent, coordVec, sin_sq_add_cos_sq]
  have ht : ‖tangent t‖ = 1 := by nlinarith [norm_nonneg (tangent t)]
  have hs := norm_deriv hd (by rw [h0,ht]; norm_num)
  rw [h0,ht,div_one] at hs
  convert hs using 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    circle,tangent,coordVec]
  linear_combination -x * sin_sq_add_cos_sq t

/-- The point and angular speed of a line with radius R, height Z and
angular slopes U,V. Each argument is allowed to vary with launch parameter. -/
theorem cylindrical_variations (hh : IsHarmonic p) (hp : Seed.Fits p)
    (t : ℝ) {R Z U V : ℝ → ℝ} {x y u v : ℝ}
    (r0 : R 0 = 1) (z0 : Z 0 = 0) (u0 : U 0 = 0) (v0 : V 0 = 0)
    (dr : HasDerivAt R x 0) (dz : HasDerivAt Z y 0)
    (du : HasDerivAt U u 0) (dv : HasDerivAt V v 0) :
    HasDerivAt (fun ε => ‖target p (R ε • circle t + Z ε • coordVec 2)‖) (-(2-cos t)*x) 0 ∧
    HasDerivAt (fun ε => ‖R ε • tangent t + U ε • circle t + V ε • coordVec 2‖) x 0 := by
  have h := (dr.smul_const (circle t)).add (dz.smul_const (coordVec 2))
  have g := ((dr.smul_const (tangent t)).add (du.smul_const (circle t))).add
    (dv.smul_const (coordVec 2))
  exact ⟨strength_variation hh hp (by simp [r0,z0]) h, length_variation (by simp [r0,u0,v0]) g⟩

end PlasmaLean.Circular.Axis
