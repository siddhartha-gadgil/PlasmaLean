/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMean

/-! # Multiplication by a bounded smooth coefficient on the angular face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

private theorem dx_product {a F : Plane → ℂ} {A : ℝ}
    (da : Differentiable ℝ a) (df : Differentiable ℝ F)
    (bound : ∀ z, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ A)
    (u : Plane) (hu : ‖u‖ = 1) (z : Plane) :
    ‖faceDx (a*F) u z‖^2 ≤ 2*A^2*‖F z‖^2 + 2*A^2*‖faceDx F u z‖^2 := by
  have bd : ‖fderiv ℝ a z u‖ ≤ A :=
    ((fderiv ℝ a z).le_opNorm _).trans (by rw [hu,mul_one]; exact (bound z).2)
  have est : ‖faceDx (a*F) u z‖ ≤ A*‖faceDx F u z‖ + A*‖F z‖ := by
    rw [faceDx,fderiv_mul (da z) (df z),add_apply]
    apply (norm_add_le _ _).trans
    simp only [smul_apply,norm_smul,faceDx]
    exact add_le_add (mul_le_mul_of_nonneg_right (bound z).1 (norm_nonneg _))
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right bd (norm_nonneg _)))
  apply (pow_le_pow_left₀ (norm_nonneg _) est 2).trans
  nlinarith [sq_nonneg (A*‖faceDx F u z‖ - A*‖F z‖)]

theorem face_first_product {a F : Plane → ℂ} {A : ℝ}
    (da : Differentiable ℝ a) (df : Differentiable ℝ F)
    (ca : Continuous (fderiv ℝ a)) (cf : Continuous (fderiv ℝ F))
    (bound : ∀ z, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ A) :
    faceFirst (a*F) ≤ 5*A^2*faceFirst F := by
  have cprod : ContDiff ℝ 1 (a*F) :=
    (contDiff_one_iff_fderiv.mpr ⟨da,ca⟩).mul (contDiff_one_iff_fderiv.mpr ⟨df,cf⟩)
  have cd (u : Plane) : Continuous (faceDx F u) := cf.clm_apply continuous_const
  have cp (u : Plane) : Continuous (faceDx (a*F) u) :=
    (contDiff_one_iff_fderiv.mp cprod).2.clm_apply continuous_const
  have cost : faceCost (a*F) ≤ A^2 * faceCost F := by
    apply faceCost_mono cprod.continuous df.continuous
    intro z
    rw [Pi.mul_apply,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound z).1 2) (sq_nonneg _)
  have dx (u : Plane) (hu : ‖u‖ = 1) := faceCost_two (cp u) df.continuous (cd u)
    (dx_product da df bound u hu)
  have nn (u : Plane) := mul_nonneg (sq_nonneg A) (faceCost_nonneg (cd u))
  unfold faceFirst
  linarith [dx (1,0) (by simp [Prod.norm_def]),dx (0,1) (by simp [Prod.norm_def]),
    nn (1,0),nn (0,1)]

end Persist

end PlasmaLean.Circular.Construction.Flow
