/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAxis
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Linearizing the field-line velocity along the circular magnetic axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open PolynomialField Harmonic Vacuum Design.RationalStellarator Real

/-- Cartesian position at angle t, radial offset x and vertical offset y. -/
def position (t x y : ℝ) : Euclid3 := (1+x) • circle t + y • coordVec 2

/-- Toroidal field component at a given angle. -/
def angular (t : ℝ) (v : Euclid3) : ℝ := -sin t * v 0 + cos t * v 1

/-- Transverse velocity for field lines using the toroidal angle as time.
Interpreted where 1+x is positive and the toroidal component is nonzero. -/
def velocity (p : Poly) (t x y : ℝ) : ℝ × ℝ :=
  let B := target p (position t x y)
  ((1+x)*radial t B / angular t B, (1+x)*B 2 / angular t B)

private theorem radial_only (p : Poly) (t x y : ℝ) :
    radial t (target p (position t x y)) = radial t (field p (position t x y)) := by
  let w := position t x y
  change radial t ((2:ℝ) • toroidal w + field p w) = radial t (field p w)
  simp only [radial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toroidal,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have e0 : w 0 = (1+x)*cos t := by simp [w, position, circle, coordVec]
  have e1 : w 1 = (1+x)*sin t := by simp [w, position, circle, coordVec]
  rw [e0, e1]; ring

private theorem vertical_only (p : Poly) (t x y : ℝ) :
    target p (position t x y) 2 = field p (position t x y) 2 := by
  change ((2:ℝ) • toroidal _ + field p _) 2 = _
  simp [toroidal]

private theorem scaled {f g : ℝ → ℝ} {d b : ℝ} (x : ℝ)
    (hf : HasDerivAt f d 0) (hg : DifferentiableAt ℝ g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = b) (hb : b ≠ 0) :
    HasDerivAt (fun ε => (1+ε*x)*f ε/g ε) (d/b) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const x).const_add 1).fun_mul hf).div
    hg.hasDerivAt (hg0 ▸ hb)
  rw [hf0, hg0] at h
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, sub_zero] at h
  rw [show d*b/b^2 = d/b by field_simp] at h
  exact h

private theorem path_deriv (t x y : ℝ) :
    HasDerivAt (fun ε : ℝ => position t (ε*x) (ε*y))
      (x • circle t + y • coordVec 2) 0 := by
  have hd := hasDerivAt_id' (0 : ℝ)
  simpa only [one_mul] using! (((hd.mul_const x).const_add 1).smul_const
    (circle t)).fun_add ((hd.mul_const y).smul_const (coordVec 2))

private theorem azimuthal {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (t x y : ℝ) :
    DifferentiableAt ℝ (fun ε : ℝ => angular t (target p (position t (ε*x) (ε*y)))) 0 ∧
    angular t (target p (position t (0*x) (0*y))) = 2-cos t := by
  have hz : position t (0*x) (0*y) = circle t := by simp [position]
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  constructor
  · have hc := (h.differentiableAt (x := position t (0*x) (0*y)) (hz ▸ circle_mem t)).comp 0
        (path_deriv t x y).differentiableAt
    have hi (i : Fin 3) := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).differentiableAt.comp 0 hc
    exact ((hi 0).const_mul _).add ((hi 1).const_mul _)
  · rw [hz, axis_field hp]
    simp [angular, tangent, coordVec]
    linear_combination (2-cos t) * sin_sq_add_cos_sq t

/-- The exact transverse field-line derivative in unscaled Cartesian offsets.
The denominator is the positive strength along the circle. -/
theorem velocity_deriv {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) (t x y : ℝ) :
    HasDerivAt (fun ε : ℝ => velocity p t (ε*x) (ε*y))
      (((-sin t/2 - (5/2)*(2-cos t)*sin (6*t))*x + ((5/2)*(2-cos t)*cos (6*t))*y)/(2-cos t),
       (((5/2)*(2-cos t)*cos (6*t))*x + (-sin t/2 + (5/2)*(2-cos t)*sin (6*t))*y)/(2-cos t)) 0 := by
  have hz : position t (0*x) (0*y) = circle t := by simp [position]
  have hb : 2-cos t ≠ 0 := by linarith [cos_le_one t]
  obtain ⟨hg, hg0⟩ := azimuthal hh hp t x y
  have hc := (((smooth p).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    0 (path_deriv t x y)
  rw [hz, map_add, map_smul, map_smul] at hc
  have hi (i : Fin 3) := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hc
  simp only [velocity, radial_only, vertical_only]
  apply HasDerivAt.prodMk
  · apply scaled x _ hg _ hg0 hb
    · have hv := ((hi 0).const_mul (cos t)).fun_add ((hi 1).const_mul (sin t))
      rw [← dRR hp t, ← dRZ hh hp t]
      have e (u v : Euclid3) : radial t u*x + radial t v*y = radial t (x • u + y • v) := by
        simp only [radial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact hv
    · rw [hz, correction hp]
      simp [radial, tangent, coordVec]; ring
  · apply scaled x _ hg _ hg0 hb
    · rw [← dZR hp t, ← dZZ hh hp t, mul_comm _ x, mul_comm _ y]
      exact hi 2
    · rw [hz, correction hp]
      simp [tangent, coordVec]

end PlasmaLean.Circular.Axis
