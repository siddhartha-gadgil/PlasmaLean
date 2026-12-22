/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCylinderDerivative
public import PlasmaLean.Design.CircularWallCylinderIntegral

/-! # Integrated derivative bound for a cylinder test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem cylinder_derivative_bound {F : ℝ → Plane → ℂ} (cf : ContDiff ℝ 1 (Function.uncurry F))
    {h : ℝ} (ph : 0 < h) :
    (∫ p in cutBox h, ‖fderiv ℝ (Function.uncurry F) p‖^2) ≤
      3 * (2*π)^2 * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cylinder_integral cf ph) (by norm_num : (0:ℝ) ≤ 3))
  rw [← integral_const_mul]
  obtain ⟨d,e⟩ := cylinder_smooth cf
  have c := ((d (1,0)).norm.pow 2).add ((d (0,1)).norm.pow 2) |>.add (e.norm.pow 2)
  exact integral_mono
    (((cf.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      (compact_cutBox h))
    ((continuous_const.mul c).continuousOn.integrableOn_compact (compact_cutBox h))
    (fun p => cylinder_derivative cf p)

end PlasmaLean.Circular.Construction.Flow.Persist
