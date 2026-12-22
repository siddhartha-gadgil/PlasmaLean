/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSweepRadius

/-! # Pulling a continuous flux back through a regular chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist


theorem pull_flux {h : ℝ} {Q T : BoxPoint → Space}
    (cq : ∀ p ∈ cutBox h, ContDiffAt ℝ 1 Q p)
    (nz : ∀ p ∈ cutBox h, boxJac cartEquiv Q p ≠ 0) (ct : ContinuousOn T (cutBox h)) :
    ∃ Z : BoxPoint → BoxPoint, ContinuousOn Z (cutBox h) ∧
      ∀ p ∈ cutBox h, fderiv ℝ Q p (Z p) = T p := by
  let A := fun p => cartEquiv.symm.toContinuousLinearMap.comp (fderiv ℝ Q p)
  have unit (p) (hp : p ∈ cutBox h) : IsUnit (A p) := by
    apply ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    apply (LinearMap.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (nz p hp))
  refine ⟨fun p => Ring.inverse (A p) (cartEquiv.symm (T p)),?_,?_⟩
  · have ca : ContinuousOn A (cutBox h) :=
      (continuousOn_const (c := cartEquiv.symm.toContinuousLinearMap)).clm_comp
        (fun p hp => ((cq p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    have ci : ContinuousOn (fun p => Ring.inverse (A p)) (cutBox h) := by
      intro p hp
      have inv : ContinuousAt Ring.inverse (A p) := NormedRing.inverse_continuousAt (unit p hp).unit
      exact inv.comp_continuousWithinAt (ca p hp)
    exact ci.clm_apply (cartEquiv.symm.continuous.comp_continuousOn ct)
  · intro p hp
    apply cartEquiv.symm.injective
    exact congrArg (fun L : BoxPoint →L[ℝ] BoxPoint => L (cartEquiv.symm (T p)))
      (Ring.mul_inverse_cancel _ (unit p hp))

end Persist

end PlasmaLean.Circular.Construction.Flow
