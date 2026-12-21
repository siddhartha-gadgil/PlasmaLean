/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionTrace

/-! # Complex area and the error in the normal column of the frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton

def area (a b : Angles) := a.1*b.2 - a.2*b.1

theorem area_det (L : Angles →L[ℂ] Angles) (a b : Angles) :
    area (L a) (L b) = L.det * area a b := by
  have det : L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have e (x : Angles) : L x = x.1 • L (1,0) + x.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [det,e a,e b]
  simp [area]
  ring

theorem area_bound (a b : Angles) : ‖area a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  unfold area
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul (norm_fst_le a) (norm_snd_le b) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le a) (norm_fst_le b) (norm_nonneg _) (norm_nonneg _))

theorem column_identity (u v n : Angles) (c : ℂ) (h : v.1 ≠ 0) :
    n - (n.1/v.1) • v - ((0,c) : Angles) =
      (0,(area u n - v.1*c - area (u-v) n)/v.1) := by
  apply Prod.ext <;> simp [area,h]
  field_simp
  ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
