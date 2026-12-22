/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMultiplier
public import PlasmaLean.Design.CircularWallProduct

/-! # Multiplication by an angular coefficient in the flat collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem cylinder_continuous {F : ℝ → Plane → ℂ} (cf : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (cylinderFirst F) := by
  obtain ⟨d,e⟩ := cylinder_smooth cf
  exact (((faceCost_continuous (F := F) cf.continuous).add
    (faceCost_continuous (F := fun t => faceDx (F t) (1,0)) (d _))).add
    (faceCost_continuous (F := fun t => faceDx (F t) (0,1)) (d _))).add
    (faceCost_continuous (F := normalDx F) e)

theorem cylinder_product {F : ℝ → Plane → ℂ} {a : Plane → ℂ} {A : ℝ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) (ca : ContDiff ℝ 1 a)
    (bd : ∀ z, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ A) (r : ℝ) :
    cylinderFirst (fun t => a*F t) r ≤ 5*A^2 * cylinderFirst F r := by
  have f := smooth_face cf r
  have h := face_first_product (ca.differentiable one_ne_zero) (f.differentiable one_ne_zero)
    (ca.continuous_fderiv one_ne_zero) (f.continuous_fderiv one_ne_zero) bd
  have c : Continuous (normalDx F r) := (cylinder_smooth cf).2.comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (r,z)))
  have eq : (fun z => deriv (fun t => (a*F t) z) r) = a * normalDx F r := by
    funext z
    have d : DifferentiableAt ℝ (fun t => F t z) r :=
      (cf.differentiable one_ne_zero (r,z)).comp r (f := fun t => (t,z))
        (differentiableAt_id.prodMk (differentiableAt_const _))
    exact deriv_const_mul _ d
  rw [cylinderFirst,eq,cylinderFirst,mul_add]
  refine add_le_add h (faceCost_mono (ca.continuous.mul c) c ?_)
  intro z
  rw [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (bd z).1 2).trans
    (by nlinarith [sq_nonneg A])) (sq_nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow
