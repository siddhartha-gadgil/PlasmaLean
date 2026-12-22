/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkPair

/-! # First-order collar pairings give the directional flux bound -/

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

structure CollarData where
  zero : CollarPair
  x : CollarPair
  y : CollarPair
  n : CollarPair
  noNormal : n.far = 0

def CollarData.control (q : CollarData) (h B D : ℝ) :=
  q.zero.control h B D ∧ q.x.control h B D ∧ q.y.control h B D ∧ q.n.control h B 0

def CollarData.test (q : CollarData) (h : ℝ) (G : ℝ → Plane → ℂ) :=
  (q.zero.apply h G + q.x.apply h (fun r => faceDx (G r) (1,0))) +
  (q.y.apply h (fun r => faceDx (G r) (0,1)) + q.n.apply h (normalDx G))

theorem CollarData.bound {q : CollarData} {h B D : ℝ} {G : ℝ → Plane → ℂ}
    (ph : 0 ≤ h) (pb : 0 ≤ B) (pd : 0 ≤ D) (control : q.control h B D)
    (cg : ContDiff ℝ 1 (Function.uncurry G)) :
    ‖q.test h G‖^2 ≤ 32 * (B * (∫ r in (0:ℝ)..h, cylinderFirst G r) + D * faceFirst (G h)) := by
  obtain ⟨c₀,c₁,c₂,c₃⟩ := control
  obtain ⟨dx,dn⟩ := cylinder_smooth cg
  have c := smooth_face cg h
  obtain ⟨pj,jx,jy⟩ := face_first_le c
  obtain ⟨_,ix,iy,iz⟩ := bulk_first_le cg ph
  have j (r) : faceCost (G r) ≤ faceFirst (G r) := by
    have e := (smooth_face cg r).continuous_fderiv one_ne_zero
    exact le_trans (le_add_of_nonneg_right (faceCost_nonneg (e.clm_apply continuous_const)))
      (le_add_of_nonneg_right (faceCost_nonneg (e.clm_apply continuous_const)))
  have i : (∫ r in (0:ℝ)..h, faceCost (G r)) ≤ ∫ r in (0:ℝ)..h, cylinderFirst G r := by
    apply intervalIntegral.integral_mono_on ph
      ((faceCost_continuous (F := G) cg.continuous).intervalIntegrable ..)
      ((cylinder_continuous cg).intervalIntegrable ..)
    intro r _
    exact (j r).trans (le_add_of_nonneg_right (faceCost_nonneg (dn.comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : Plane => (r,z))))))
  have a := q.zero.bound (G := G) ph pb pd c₀ cg.continuous i (j h)
  have b := q.x.bound (G := fun r => faceDx (G r) (1,0)) ph pb pd c₁ (dx _) ix jx
  have e := q.y.bound (G := fun r => faceDx (G r) (0,1)) ph pb pd c₂ (dx _) iy jy
  have d := q.n.bound (G := normalDx G) ph pb le_rfl c₃ dn iz le_rfl
  rw [zero_mul,add_zero] at d
  unfold test
  apply pair_add.trans
  have sum₁ := pair_add.trans (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 2))
  have sum₂ := pair_add.trans (mul_le_mul_of_nonneg_left (add_le_add e d) (by norm_num : (0:ℝ) ≤ 2))
  linarith [mul_nonneg pd pj]

end Persist

end PlasmaLean.Circular.Construction.Flow
