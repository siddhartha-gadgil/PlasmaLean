/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDensityEnergy

/-! # Controlling single derivatives by the total collar energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

theorem face_first_le {F : Plane → ℂ} (cf : ContDiff ℝ 1 F) :
    0 ≤ faceFirst F ∧ faceCost (faceDx F (1,0)) ≤ faceFirst F ∧
      faceCost (faceDx F (0,1)) ≤ faceFirst F := by
  have d (w : Plane) : Continuous (faceDx F w) :=
    (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have a := faceCost_nonneg cf.continuous
  have b := faceCost_nonneg (d (1,0))
  have c := faceCost_nonneg (d (0,1))
  unfold faceFirst
  exact ⟨add_nonneg (add_nonneg a b) c,by linarith,by linarith⟩

theorem bulk_first_le {F : ℝ → Plane → ℂ} {h : ℝ} (cf : ContDiff ℝ 1 (Function.uncurry F))
    (ph : 0 ≤ h) :
    let I := ∫ r in (0:ℝ)..h, cylinderFirst F r
    0 ≤ I ∧ (∫ r in (0:ℝ)..h, faceCost (faceDx (F r) (1,0))) ≤ I ∧
      (∫ r in (0:ℝ)..h, faceCost (faceDx (F r) (0,1))) ≤ I ∧
      (∫ r in (0:ℝ)..h, faceCost (normalDx F r)) ≤ I := by
  obtain ⟨d,e⟩ := cylinder_smooth cf
  have f (r) := face_first_le (smooth_face cf r)
  have n (r) : 0 ≤ faceCost (normalDx F r) := faceCost_nonneg
    (e.comp (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (r,z))))
  have t (r) : faceFirst (F r) ≤ cylinderFirst F r := le_add_of_nonneg_right (n r)
  have cmp (G : ℝ → Plane → ℂ) (cg : Continuous (Function.uncurry G))
      (bd : ∀ r, faceCost (G r) ≤ cylinderFirst F r) :
      (∫ r in (0:ℝ)..h, faceCost (G r)) ≤ ∫ r in (0:ℝ)..h, cylinderFirst F r :=
    intervalIntegral.integral_mono_on ph ((faceCost_continuous (F := G) cg).intervalIntegrable 0 h)
      ((cylinder_continuous cf).intervalIntegrable 0 h) (fun r _ => bd r)
  exact ⟨intervalIntegral.integral_nonneg ph (fun r _ => (f r).1.trans (t r)),
    cmp (fun r => faceDx (F r) (1,0)) (d _) (fun r => (f r).2.1.trans (t r)),
    cmp (fun r => faceDx (F r) (0,1)) (d _) (fun r => (f r).2.2.trans (t r)),
    cmp (normalDx F) e (fun r => le_add_of_nonneg_left (f r).1)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
