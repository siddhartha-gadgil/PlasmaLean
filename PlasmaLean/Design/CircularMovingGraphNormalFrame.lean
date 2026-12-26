/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalAngular

/-! # Normal flux from two angular derivatives and a divergence equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

variable (Q : AmbientShift) (T : Space) {A : Space → Space →L[ℝ] Space}

/-- Area vector of the two angular generators. -/
def angularNormal (x : Space) := cross (P.generator x) (Q.generator x)

/-- The scalar triple product of the two generators and a constant direction. -/
def frameVolume (x : Space) := ⟪P.angularNormal Q x,T⟫

theorem frameVolume_regular : ContDiff ℝ ∞ (P.frameVolume Q T) :=
  ((crossBilinear.contDiff.comp P.generator_regular).clm_apply Q.generator_regular).inner ℝ
    contDiff_const

/-- Move a smooth test row across the coefficient matrix. -/
def dualRow (A : Space → Space →L[ℝ] Space) (Z : Space → Space) (x : Space) :=
  (A x).adjoint (Z x)

theorem dualRow_regular (ca : ContDiff ℝ 1 A) {Z : Space → Space} (cz : ContDiff ℝ 1 Z) :
    ContDiff ℝ 1 (dualRow A Z) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (adj.contDiff.comp ca).clm_apply cz

theorem dualRow_pair (Z : Space → Space) (x u : Space) :
    ⟪dualRow A Z x,u⟫ = ⟪Z x,A x u⟫ := ContinuousLinearMap.adjoint_inner_left _ _ _

theorem frame_decompose (X Y T V : Space) :
    ⟪cross X Y,T⟫ • V =
      ⟪cross Y T,V⟫ • X + ⟪cross T X,V⟫ • Y + ⟪cross X Y,V⟫ • T := by
  ext i
  fin_cases i <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

/-- Scalar derivative of the normal flux recovered from the divergence equation.
No derivative of the unknown in a transverse direction occurs on this right hand side. -/
def fluxRate (A : Space → Space →L[ℝ] Space) (g : Space → ℝ)
    (v w z : gradientSpace U) (x : Space) :=
  P.frameVolume Q T x * g x +
  ⟪dualRow A (gradient (P.frameVolume Q T)) x,v.val x⟫ -
  P.scalarRate (dualRow A (fun y => cross (Q.generator y) T)) v w x -
  Q.scalarRate (dualRow A (fun y => cross T (P.generator y))) v z x

theorem frame_product {φ : Space → ℝ} (c : ContDiff ℝ 1 φ) (x u : Space) :
    ⟪gradient (φ * P.frameVolume Q T) x,A x u⟫ =
      φ x * ⟪dualRow A (gradient (P.frameVolume Q T)) x,u⟫ +
      P.angular φ x * ⟪dualRow A (fun y => cross (Q.generator y) T) x,u⟫ +
      Q.angular φ x * ⟪dualRow A (fun y => cross T (P.generator y)) x,u⟫ +
      fderiv ℝ φ x T * ⟪dualRow A (P.angularNormal Q) x,u⟫ := by
  have h := congrArg (fderiv ℝ φ x)
    (frame_decompose (P.generator x) (Q.generator x) T (A x u))
  simp only [map_add,map_smul,smul_eq_mul] at h
  simp only [dualRow_pair,inner_gradient_left,angular,angularNormal]
  rw [fderiv_mul (c.differentiable one_ne_zero x)
    ((P.frameVolume_regular Q T).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,frameVolume,angularNormal]
  rw [h]
  ring

/-- Weak divergence on interior tests. -/
def WeakDiv (A : Space → Space →L[ℝ] Space) (g : Space → ℝ) (v : gradientSpace U) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ x in U, ⟪gradient ψ x,A x (v.val x)⟫) = -(∫ x in U, ψ x * g x)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
