/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReferenceShellEndpoints

/-! # Jacobian of a deformed box chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

theorem compose_jac {P : BoxPoint → Space} {Φ : Space → Space} {p : BoxPoint}
    (cp : DifferentiableAt ℝ P p) (cf : DifferentiableAt ℝ Φ (P p)) :
    boxJac cartEquiv (Φ ∘ P) p = boxJac cartEquiv P p * |(fderiv ℝ Φ (P p)).det| := by
  unfold boxJac
  rw [fderiv_comp p cf cp, mul_comm, ← abs_mul]
  let D := (fderiv ℝ Φ (P p)).toLinearMap
  let E := (cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ P p)).toLinearMap
  apply congrArg abs
  change _ = LinearMap.det D * LinearMap.det E
  rw [← LinearMap.det_conj D cartEquiv.symm.toLinearEquiv, ← LinearMap.det_comp]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  change cartEquiv.symm (D (fderiv ℝ P p v)) =
    cartEquiv.symm (D (cartEquiv (cartEquiv.symm (fderiv ℝ P p v))))
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Persist

end PlasmaLean.Circular.Construction.Flow
