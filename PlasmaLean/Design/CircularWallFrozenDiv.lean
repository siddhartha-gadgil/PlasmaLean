/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMappedShellEndpoints

/-! # Weak divergence under frozen magnetic transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem frozen_div {D : Set Space} (cp : IsCompact D) (Φ : Space ≃ₜ Space)
    (Y B : Space → Space) (reg : ContDiff ℝ 1 Φ)
    (law : ∀ x ∈ D, |(fderiv ℝ Φ x).det| • B (Φ x) = fderiv ℝ Φ x (Y x))
    (div : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x in D, fderiv ℝ ψ x (Y x)) = 0) :
    ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x in Φ '' D, fderiv ℝ ψ x (B x)) = 0 := by
  intro ψ test supp
  have d := reg.differentiable one_ne_zero
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet
    (fun x _ => (d x).hasFDerivAt.hasFDerivWithinAt) Φ.injective.injOn]
  refine Eq.trans ?_ (div (ψ ∘ Φ) (test.comp reg) (supp.comp_homeomorph Φ))
  apply setIntegral_congr_fun cp.measurableSet
  intro x hx
  dsimp only
  rw [← map_smul,law x hx,fderiv_comp x (test.differentiable one_ne_zero _) (d x),
    ContinuousLinearMap.comp_apply]

end PlasmaLean.Circular.Construction.Flow.Persist
