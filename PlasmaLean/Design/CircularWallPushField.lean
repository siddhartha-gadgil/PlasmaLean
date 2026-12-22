/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrozenDiv

/-! # A continuous flux-preserving competitor on the displaced shell -/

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

def pushField (Φ : Space ≃ₜ Space) (Y : Space → Space) (x : Space) :=
  |(fderiv ℝ Φ (Φ.symm x)).det|⁻¹ • fderiv ℝ Φ (Φ.symm x) (Y (Φ.symm x))

theorem push_law {D : Set Space} {Φ : Space ≃ₜ Space} (Y : Space → Space)
    (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) (x : Space) (hx : x ∈ D) :
    |(fderiv ℝ Φ x).det| • pushField Φ Y (Φ x) = fderiv ℝ Φ x (Y x) := by
  simp only [pushField,Φ.symm_apply_apply,smul_inv_smul₀ (abs_ne_zero.mpr (nz x hx))]

theorem push_cont {D : Set Space} {Φ : Space ≃ₜ Space} {Y : Space → Space}
    (reg : ContDiff ℝ 1 Φ) (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0)
    (cy : ContinuousOn Y D) : ContinuousOn (pushField Φ Y) (Φ '' D) := by
  have c := reg.continuous_fderiv one_ne_zero
  have det := (ContinuousLinearMap.continuous_det.comp c).abs
  have m : MapsTo Φ.symm (Φ '' D) D := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx
  exact ((det.continuousOn.inv₀ (fun x hx => abs_ne_zero.mpr (nz x hx))).smul
    (c.continuousOn.clm_apply cy)).comp Φ.symm.continuous.continuousOn m

end Persist

end PlasmaLean.Circular.Construction.Flow
