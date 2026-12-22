/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMappedShellEndpoints

/-! # The frozen field preserves both angular fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

theorem frozen_cuts {P : BoxPoint → Space} {Φ : Space ≃ₜ Space} {W Z : BoxPoint → BoxPoint}
    {Y B : Space → Space} (cp : ContDiff ℝ 1 P) (reg : ContDiff ℝ 1 Φ)
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv (Φ ∘ P) p ≠ 0)
    (law : ∀ x ∈ P '' cutBox 1, |(fderiv ℝ Φ x).det| • B (Φ x) = fderiv ℝ Φ x (Y x))
    (ref : ∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p))
    (mov : ∀ p ∈ cutBox 1, fderiv ℝ (Φ ∘ P) p (Z p) =
      boxJac cartEquiv (Φ ∘ P) p • B ((Φ ∘ P) p)) : TwoCuts 1 W Z := by
  have eq (p : BoxPoint) (hp : p ∈ cutBox 1) : W p = Z p := by
    have dp := cp.differentiable one_ne_zero p
    have df := reg.differentiable one_ne_zero (P p)
    have same : fderiv ℝ (Φ ∘ P) p (W p) = fderiv ℝ (Φ ∘ P) p (Z p) := by
      rw [mov p hp, compose_jac dp df, mul_smul, Function.comp_apply,
        law _ ⟨p,hp,rfl⟩, fderiv_comp p df dp, ContinuousLinearMap.comp_apply, ref p hp, map_smul]
    let A := (cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ (Φ ∘ P) p)).toLinearMap
    have unit : IsUnit A := (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (nz p hp)))
    have left (y : BoxPoint) :
        (↑(unit.unit⁻¹) : BoxPoint →ₗ[ℝ] BoxPoint) (A y) = y :=
      congrArg (fun L : BoxPoint →ₗ[ℝ] BoxPoint => L y) unit.unit.inv_mul
    have em : A (W p) = A (Z p) := congrArg cartEquiv.symm same
    exact (left _).symm.trans ((congrArg _ em).trans (left _))
  have m := left_mem_Icc.mpr two_pi_pos.le
  constructor
  · unfold firstCut
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp only [eq (r,0,y) ⟨hr,m,hy⟩]
  · unfold secondCut
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [eq (r,x,0) ⟨hr,hx,m⟩]

end Persist

end PlasmaLean.Circular.Construction.Flow
