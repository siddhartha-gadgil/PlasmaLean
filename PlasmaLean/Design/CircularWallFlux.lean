/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallComplexTests
public import PlasmaLean.Design.CircularWallSymbol

/-! # Testing a collar flux inequality with the weighted extensions -/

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

abbrev FaceTest := (Plane → ℂ) →ₗ[ℂ] ℂ

def CollarFlux (T : FaceTest) (U : Plane → Plane) (C E D h : ℝ) :=
  ∀ F : ℝ → Plane → ℂ, AnalyticOnNhd ℝ (Function.uncurry F) univ →
    (∀ r, FacePeriodic (F r)) →
    ‖T (faceDir U (F 0))‖^2 ≤
      C * (E * (∫ r in (0:ℝ)..h, cylinderFirst F r) + D * faceFirst (F h))

theorem ExtensionBound.test {a : Label} (ex : ExtensionBound a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : FaceTest} {U : Plane → Plane} {C E D h : ℝ},
      0 ≤ C → 0 ≤ E → 0 ≤ D → 0 < h → CollarFlux T U C E D h →
      ∀ S b, ‖T (faceDir U ((fun z => (a z : ℂ))*facePoly S b))‖^2 ≤
        C*K*(E+D/h)*faceBudget S b := by
  obtain ⟨K,pk,ext⟩ := ex
  refine ⟨K,pk,?_⟩
  intro T U C E D h pc pe pd ph test S b
  obtain ⟨F,tr,af,per,get⟩ := ext S b
  obtain ⟨bulk,far⟩ := get h ph
  rw [← tr]
  apply (test F af per).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left bulk pe) (mul_le_mul_of_nonneg_left far pd)) pc)
  exact le_of_eq (by ring)

theorem test_remainder {T : FaceTest} {D M : ℝ} {a : Label}
    (pd : 0 ≤ D) (dual : ∀ φ, Continuous φ → ‖T φ‖^2 ≤ D*faceCost φ)
    (ca : Continuous a) (bd : ∀ z, |a z| ≤ M) (S b) :
    ‖T ((fun z => (a z : ℂ))*facePoly S b)‖^2 ≤ D*M^2*faceBudget S b := by
  have c := (facePoly_diff S b).continuous
  have e := (Complex.continuous_ofReal.comp ca).mul c
  apply (dual _ e).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((faceCost_mono e c ?_).trans
    (mul_le_mul_of_nonneg_left (face_le_budget S b) (sq_nonneg M))) pd
  intro z
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd z) _) (sq_nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow
