/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCylinder

/-! # Integral estimates for the angular face norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory

theorem faceCost_real (F : Plane → ℂ) :
    faceCost F = ((2*π)⁻¹)^2 * ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, ‖F (x,y)‖^2 := by
  rw [faceCost,faceMean]
  simp only [intervalIntegral.integral_ofReal,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.ofReal_re]

private theorem int_two {f g h : ℝ → ℝ} {A B : ℝ} (cf : Continuous f)
    (cg : Continuous g) (ch : Continuous h) (le : ∀ z, f z ≤ A*g z + B*h z) :
    (∫ r in (0:ℝ)..2*π, f r) ≤ A*(∫ r in (0:ℝ)..2*π, g r) + B*(∫ r in (0:ℝ)..2*π, h r) := by
  have ag : Continuous (fun z => A*g z) := continuous_const.mul cg
  have bh : Continuous (fun z => B*h z) := continuous_const.mul ch
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul B,
    ← intervalIntegral.integral_add (ag.intervalIntegrable ..) (bh.intervalIntegrable ..)]
  exact intervalIntegral.integral_mono_on two_pi_pos.le (cf.intervalIntegrable ..)
    ((ag.add bh).intervalIntegrable ..) (fun z _ => le z)

theorem faceCost_two {F G H : Plane → ℂ} {A B : ℝ} (cf : Continuous F)
    (cg : Continuous G) (ch : Continuous H)
    (bound : ∀ z, ‖F z‖^2 ≤ A*‖G z‖^2+B*‖H z‖^2) :
    faceCost F ≤ A*faceCost G+B*faceCost H := by
  have c {Y : Plane → ℂ} (cy : Continuous Y) :
      Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, ‖Y (x,y)‖^2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cy.norm.pow 2
  simp only [faceCost_real]
  rw [mul_left_comm A,mul_left_comm B,← mul_add]
  refine mul_le_mul_of_nonneg_left (int_two (c cf) (c cg) (c ch) ?_) (sq_nonneg _)
  intro x
  exact int_two (f := fun y => ‖F (x,y)‖^2) (g := fun y => ‖G (x,y)‖^2)
    (h := fun y => ‖H (x,y)‖^2) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun y => bound (x,y))

theorem faceCost_mono {F G : Plane → ℂ} {A : ℝ} (cf : Continuous F) (cg : Continuous G)
    (bound : ∀ z, ‖F z‖^2 ≤ A*‖G z‖^2) : faceCost F ≤ A*faceCost G := by
  simpa using faceCost_two (A := A) (B := 0) cf cg cg (fun z => by simpa using bound z)

theorem faceCost_nonneg {F : Plane → ℂ} (cf : Continuous F) : 0 ≤ faceCost F := by
  simpa [faceCost_real] using faceCost_mono (A := 1) (F := fun _ => 0) continuous_const cf
    (fun z => by simp)

theorem faceCost_continuous {F : ℝ → Plane → ℂ}
    (c : Continuous (fun p : ℝ × Plane => F p.1 p.2)) :
    Continuous (fun r => faceCost (F r)) := by
  simp only [faceCost_real]
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (c.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by
    fun_prop)).norm.pow 2

end PlasmaLean.Circular.Construction.Flow.Persist
