/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRadial

/-! # Bulk and opposite-face estimates on a flat collar -/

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

def faceFirst (F : Plane → ℂ) :=
  faceCost F + faceCost (faceDx F (1,0)) + faceCost (faceDx F (0,1))

def cylinderFirst (F : ℝ → Plane → ℂ) (r : ℝ) :=
  faceFirst (F r) + faceCost (fun z => deriv (fun s => F s z) r)

theorem face_first (S : Finset FaceMode) (a : FaceMode → ℂ) (r : ℝ) :
    faceFirst (extensionPoly S a r) = sliceBudget S a r := by
  unfold faceFirst extensionPoly sliceBudget
  rw [face_dx,face_dx,face_parseval,face_parseval,face_parseval,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero,zero_add,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,mul_pow,sq_abs]
  rw [show halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 from Real.sq_sqrt (by positivity)]
  ring

theorem cylinder_first (S : Finset FaceMode) (a : FaceMode → ℂ) (r : ℝ) :
    cylinderFirst (extensionPoly S a) r = 2 * sliceBudget S a r := by
  rw [cylinderFirst,face_first,extension_radial,face_parseval,two_mul]
  congr 1
  simp only [sliceBudget,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem extension_analytic (S : Finset FaceMode) (a : FaceMode → ℂ) :
    AnalyticOnNhd ℝ (fun p : ℝ × Plane => extensionPoly S a p.1 p.2) univ := by
  intro p _
  unfold extensionPoly facePoly damp faceWave CoilControl.Newton.wave embedPoint
  simp only [phaseK_apply,← Complex.ofRealCLM_apply]
  apply ContDiffAt.analyticAt
  fun_prop

theorem cylinder_extension (S : Finset FaceMode) (a : FaceMode → ℂ) :
    ∃ F : ℝ → Plane → ℂ, F 0 = facePoly S a ∧
      AnalyticOnNhd ℝ (fun p : ℝ × Plane => F p.1 p.2) univ ∧ ∀ h : ℝ, 0 < h →
      (∫ r in (0:ℝ)..h, cylinderFirst F r) ≤ faceBudget S a ∧
      faceFirst (F h) ≤ (1/h)*faceBudget S a := by
  refine ⟨extensionPoly S a,extension_zero S a,extension_analytic S a,fun h ph => ?_⟩
  simp only [cylinder_first,face_first]
  exact ⟨cylinder_bound S a ph.le,slice_bound S a ph⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
