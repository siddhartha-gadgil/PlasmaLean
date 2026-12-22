/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTrialShellEndpoints
public import PlasmaLean.Theory.Fields.QSLinearSystem

/-! # Gradients as curl-free tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open InnerProductSpace

open scoped ComplexConjugate

open MeasureTheory


theorem gradient_test {ψ : Space → ℝ} (h : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (gradient ψ) ∧ ∀ x, curlOp (fderiv ℝ (gradient ψ) x) = 0 := by
  refine ⟨?_,fun x => QSLinear.curlOp_fderiv_gradient h.contDiffAt⟩
  exact (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (h.fderiv_right (by norm_num))

end PlasmaLean.Circular.Construction.Flow.Persist
