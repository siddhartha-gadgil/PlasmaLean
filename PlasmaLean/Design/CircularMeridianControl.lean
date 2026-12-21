/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianPeriods
public import PlasmaLean.Design.CircularCoilPeriod

/-! # The meridian response survives periodic gradient corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Forms

variable {R z : ℝ → ℝ → ℝ} {μ : ℝ}

theorem normalized_link (tor : PeriodicC2Torus R z) (thin : Thin R z) (hp : 0 < μ)
    (ω : ℝ) {h : ℝ × ℝ → ℝ} (ch : ContDiff ℝ 1 h)
    (pa : ∀ x y, h (x+2*π,y) = h (x,y)) (pu : ∀ x y, h (x,y+2*π) = h (x,y)) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v ∧
      (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      ∀ p, torusForm (linkField μ 1) R z p (ω,1) + fderiv ℝ h p (ω,1) =
        (axisPeriod (linkField μ 1)/(2*π)) * (1 + fderiv ℝ v p (ω,1)) := by
  obtain ⟨g,cg,pg,qg,dg⟩ := link_potential tor thin μ 1
  let c := axisPeriod (linkField μ 1)/(2*π)
  have nz : c ≠ 0 := div_ne_zero (link_axis_neg hp).ne two_pi_pos.ne'
  refine ⟨c⁻¹ • (g+h), (cg.add ch).const_smul c⁻¹, ?_, ?_, ?_⟩
  · intro x y
    have e : g (x+2*π,y) = g (x,y) := by simpa using pg (x,y)
    simp only [Pi.smul_apply,Pi.add_apply,e,pa]
  · intro x y
    have e : g (x,y+2*π) = g (x,y) := by simpa using qg (x,y)
    simp only [Pi.smul_apply,Pi.add_apply,e,pu]
  intro p
  have d := (((cg.differentiable one_ne_zero p).hasFDerivAt.add
    (ch.differentiable one_ne_zero p).hasFDerivAt).const_smul c⁻¹).fderiv
  rw [dg p,d]
  simp only [add_apply,smul_apply,
    show ContinuousLinearMap.snd ℝ ℝ ℝ (ω,1) = 1 from rfl,smul_eq_mul,mul_one]
  change _ + c + _ = c * _
  rw [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  ring

theorem link_control (tor : PeriodicC2Torus R z) (thin : Thin R z) (hp : 0 < μ)
    (ω : ℝ) {h : ℝ × ℝ → ℝ} (ch : ContDiff ℝ 1 h)
    (pa : ∀ x y, h (x+2*π,y) = h (x,y)) (pu : ∀ x y, h (x,y+2*π) = h (x,y)) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      torusForm (linkField μ 1) R z (x,y) (ω,1) + fderiv ℝ h (x,y) (ω,1)) =
      2*π*axisPeriod (linkField μ 1) := by
  obtain ⟨v,cv,a,b,eq⟩ := normalized_link tor thin hp ω ch pa pu
  simp_rw [eq,intervalIntegral.integral_const_mul]
  rw [meridian_mean ω cv a b]
  field_simp

theorem link_control_neg (tor : PeriodicC2Torus R z) (thin : Thin R z) (hp : 0 < μ)
    (ω : ℝ) {h : ℝ × ℝ → ℝ} (ch : ContDiff ℝ 1 h)
    (pa : ∀ x y, h (x+2*π,y) = h (x,y)) (pu : ∀ x y, h (x,y+2*π) = h (x,y)) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      torusForm (linkField μ 1) R z (x,y) (ω,1) + fderiv ℝ h (x,y) (ω,1)) < 0 := by
  rw [link_control tor thin hp ω ch pa pu]
  exact mul_neg_of_pos_of_neg two_pi_pos (link_axis_neg hp)

end PlasmaLean.Circular.CoilControl
