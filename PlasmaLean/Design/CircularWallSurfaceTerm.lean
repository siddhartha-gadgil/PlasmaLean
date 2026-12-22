/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPairingEnergy

/-! # Surface energy under a change of density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory

def surfaceTerm (A : Label) (ρ : Plane → ℂ) :=
  ((2*π)⁻¹)^2 * ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, A (x,y)*‖ρ (x,y)‖^2

private theorem average_mono {f g : Label} (cf : Continuous f) (cg : Continuous g)
    (le : ∀ z, f z ≤ g z) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f (x,y)) ≤
      ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, g (x,y) := by
  have c {a : Label} (ca : Continuous a) :
      Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, a (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ca
  apply intervalIntegral.integral_mono_on two_pi_pos.le ((c cf).intervalIntegrable ..)
    ((c cg).intervalIntegrable ..)
  intro x _
  exact intervalIntegral.integral_mono_on two_pi_pos.le
    ((show Continuous (fun y : ℝ => f (x,y)) from cf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
    ((show Continuous (fun y : ℝ => g (x,y)) from cg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..)
    (fun y _ => le (x,y))

theorem surface_bound {A : Label} {ρ : Plane → ℂ} {J : ℝ} (f : ClockFace)
    (ca : Continuous A) (cρ : Continuous ρ) (lim : ∀ z, -J*(f.speed z)^2 ≤ A z) :
    -J*f.mass ρ ≤ surfaceTerm A ρ := by
  have cs := f.an.continuous
  have low (z : Plane) : -J*‖f.weighted ρ z‖^2 ≤ A z*‖ρ z‖^2 := by
    simp only [ClockFace.weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [mul_comm (‖ρ z‖^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lim z) (sq_nonneg _)
  have cw : Continuous (f.weighted ρ) := cρ.mul (Complex.continuous_ofReal.comp cs)
  have h := average_mono (f := fun z => -J*‖f.weighted ρ z‖^2)
    (g := fun z => A z*‖ρ z‖^2) (continuous_const.mul (cw.norm.pow 2)) (ca.mul (cρ.norm.pow 2)) low
  simp only [intervalIntegral.integral_const_mul] at h
  rw [ClockFace.mass,faceCost_real,mul_left_comm,surfaceTerm]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem surface_density {A d : Label} {ρ : Plane → ℂ} (pd : ∀ z, 0 < d z) :
    surfaceTerm (fun z => A z / d z) (fun z => (d z:ℂ)*ρ z) =
      surfaceTerm (fun z => d z*A z) ρ := by
  have eq (z : Plane) : A z / d z * ‖(d z:ℂ)*ρ z‖^2 = d z*A z*‖ρ z‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    have := pd z
    field_simp
  simp only [surfaceTerm,eq]

end PlasmaLean.Circular.Construction.Flow.Persist
