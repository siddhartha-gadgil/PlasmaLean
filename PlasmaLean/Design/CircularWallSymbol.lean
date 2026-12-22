/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrameExtension

/-! # Fourier symbols of directional tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

theorem face_symbol (T : (Plane → ℂ) →ₗ[ℂ] ℂ) (S : Finset FaceMode)
    (b : FaceMode → ℂ) (w : Plane) :
    ‖T (faceDx (facePoly S b) w)‖^2 =
      ‖∑ k ∈ S, (((k.1:ℂ)*w.1+(k.2:ℂ)*w.2)*T (faceWave k))*b k‖^2 := by
  have poly (a : FaceMode → ℂ) : facePoly S a = ∑ k ∈ S, a k • faceWave k := by
    funext z
    simp [facePoly,Finset.sum_apply]
  have eq : T (faceDx (facePoly S b) w) =
      Complex.I * ∑ k ∈ S, (((k.1:ℂ)*w.1+(k.2:ℂ)*w.2)*T (faceWave k))*b k := by
    rw [face_dx,poly,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul]
    ring
  rw [eq,norm_mul,Complex.norm_I,one_mul]

theorem facePoly_diff (S : Finset FaceMode) (b : FaceMode → ℂ) :
    Differentiable ℝ (facePoly S b) := by
  unfold facePoly
  exact Differentiable.fun_sum fun k _ => (faceWave_diff k).const_mul _

theorem face_le_budget (S : Finset FaceMode) (b : FaceMode → ℂ) :
    faceCost (facePoly S b) ≤ faceBudget S b := by
  rw [face_parseval,faceBudget]
  exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _) (halfWeight_one k)

theorem faceBudget_nonneg (S : Finset FaceMode) (b : FaceMode → ℂ) :
    0 ≤ faceBudget S b :=
  (faceCost_nonneg (facePoly_diff S b).continuous).trans (face_le_budget S b)

end PlasmaLean.Circular.Construction.Flow.Persist
