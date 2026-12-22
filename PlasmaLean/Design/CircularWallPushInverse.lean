/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMomentCost

/-! # Inverting the flux-preserving pushforward -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

private theorem homeo_derivatives (Φ : Space ≃ₜ Space) (reg : ContDiff ℝ 1 Φ)
    (inv : ContDiff ℝ 1 Φ.symm) (x : Space) :
    (fderiv ℝ Φ.symm (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ Space ∧
    (fderiv ℝ Φ.symm (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
  have e : (fderiv ℝ Φ.symm (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ Space := by
    rw [← fderiv_comp x (inv.differentiable one_ne_zero _) (reg.differentiable one_ne_zero _),
      show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, fderiv_id]
  have mul (L M : Space →L[ℝ] Space) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  refine ⟨e,?_⟩
  rw [← mul,e]
  exact LinearMap.det_id

theorem homeo_nz (Φ : Space ≃ₜ Space) (reg : ContDiff ℝ 1 Φ) (inv : ContDiff ℝ 1 Φ.symm)
    (x : Space) : (fderiv ℝ Φ x).det ≠ 0 := by
  intro h
  have e := (homeo_derivatives Φ reg inv x).2
  rw [h,mul_zero] at e
  exact zero_ne_one e

theorem push_inverse (Φ : Space ≃ₜ Space) (reg : ContDiff ℝ 1 Φ) (inv : ContDiff ℝ 1 Φ.symm)
    (Y : Space → Space) : pushField Φ.symm (pushField Φ Y) = Y := by
  funext x
  obtain ⟨e,d⟩ := homeo_derivatives Φ reg inv x
  simp only [pushField,Homeomorph.symm_symm,Homeomorph.symm_apply_apply,map_smul,smul_smul]
  rw [← mul_inv,← abs_mul,d,abs_one,inv_one,one_smul]
  exact DFunLike.congr_fun e (Y x)

end Persist

end PlasmaLean.Circular.Construction.Flow
