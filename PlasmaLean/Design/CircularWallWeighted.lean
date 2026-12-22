/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulk

/-! # Periodic extensions of trigonometric tests multiplied by analytic coefficients -/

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

def FacePeriodic (a : Plane → ℂ) :=
  (∀ x y, a (x+2*π,y) = a (x,y)) ∧ (∀ x y, a (x,y+2*π) = a (x,y))

theorem polynomial_periodic (S : Finset FaceMode) (a : FaceMode → ℂ) :
    FacePeriodic (facePoly S a) := by
  constructor <;> intro x y <;> simp [facePoly,faceWave,embedPoint,wave_a,wave_u]

theorem weighted_extension {a : Plane → ℂ} (aa : AnalyticOnNhd ℝ a univ) (pa : FacePeriodic a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode) (b : FaceMode → ℂ),
      ∃ F : ℝ → Plane → ℂ, F 0 = a * facePoly S b ∧
        AnalyticOnNhd ℝ (Function.uncurry F) univ ∧ (∀ r, FacePeriodic (F r)) ∧
        ∀ h : ℝ, 0 < h →
        (∫ r in (0:ℝ)..h, cylinderFirst F r) ≤ C * faceBudget S b ∧
        faceFirst (F h) ≤ C*((1/h)*faceBudget S b) := by
  have ca : ContDiff ℝ 1 a := aa.contDiff
  obtain ⟨A,pA,bd⟩ := multiplier_bound ca pa.1 pa.2
  refine ⟨5*A^2,by positivity,?_⟩
  intro S b
  let G := extensionPoly S b
  let F := fun r => a * G r
  have ag : AnalyticOnNhd ℝ (Function.uncurry G) univ := extension_analytic S b
  have af : AnalyticOnNhd ℝ (Function.uncurry F) univ :=
    fun z hz => ((aa z.2 trivial).comp analyticAt_snd).mul (ag z hz)
  refine ⟨F,by simp [F,G,extension_zero],af,?_,?_⟩
  · intro r
    have p : FacePeriodic (G r) := polynomial_periodic _ _
    constructor <;> intro x y <;> simp [F,pa.1,pa.2,p.1,p.2]
  intro h ph
  have cg : ContDiff ℝ 1 (Function.uncurry G) := ag.contDiff
  have cf : ContDiff ℝ 1 (Function.uncurry F) := af.contDiff
  constructor
  · have le := intervalIntegral.integral_mono_on (μ := volume) ph.le
      ((cylinder_continuous cf).intervalIntegrable 0 h)
      ((continuous_const.mul (cylinder_continuous cg)).intervalIntegrable 0 h)
      (fun t _ => cylinder_product cg ca bd t)
    simp only [Pi.mul_apply,intervalIntegral.integral_const_mul] at le
    apply le.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [G,cylinder_first]
    exact cylinder_bound S b ph.le
  have f := smooth_face cg h
  apply (face_first_product (ca.differentiable one_ne_zero) (f.differentiable one_ne_zero)
    (ca.continuous_fderiv one_ne_zero) (f.continuous_fderiv one_ne_zero) bd).trans
  rw [show faceFirst (G h) = _ from face_first S b h]
  exact mul_le_mul_of_nonneg_left (slice_bound S b ph) (by positivity)

end Persist

end PlasmaLean.Circular.Construction.Flow
