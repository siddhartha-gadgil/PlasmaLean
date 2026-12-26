/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphOrientation

/-! # Divergence of transported graph corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift Fields.QSRank
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L : Set Space} {B : Space → Space}
    {t : X} {Ψ : Space ≃ₜ Space} {φ : Space → ℝ}

theorem gradient_transport (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (c : ContDiff ℝ 1 φ) (x : Space) :
    (fderiv ℝ Ψ x).inverse.adjoint (gradient (φ ∘ Ψ) x) = gradient φ (Ψ x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp x (c.differentiable one_ne_zero _) (p.differentiable (by norm_num) _),
    ContinuousLinearMap.comp_apply,(inv x).self_apply_inverse]

theorem div_transport (e : ∀ y, Ψ y = y + D t y) (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (mu : MeasurableSet U)
    (c : ContDiff ℝ 1 φ) (v : Space → Space) :
    (∫ y in Ψ '' U, ⟪transported Ψ v y,gradient φ y⟫) =
    ∫ x in U, ⟪metric D t x (v x),gradient (φ ∘ Ψ) x⟫ := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (p.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  have j : jac D t x = fderiv ℝ Ψ x := by rw [jac,← show ⇑Ψ = _ from funext e]
  rw [transported,Ψ.symm_apply_apply,smul_eq_mul,metric,j,smul_apply,real_inner_smul_left,
    ContinuousLinearMap.comp_apply,← gradient_transport p inv c x,
    ContinuousLinearMap.adjoint_inner_right]

theorem correction_flux (e : ∀ y, Ψ y = y + D t y) (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (mu : MeasurableSet U)
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ)
    {v : gradientSpace U} (sol : WeakCorrection D U B t v) :
    (∫ y in Ψ '' U, ⟪transported Ψ v.val y,gradient φ y⟫) =
    ∫ x in U, ⟪B x - metric D t x (B x),gradient (φ ∘ Ψ) x⟫ := by
  rw [div_transport D e p inv mu (c.of_le (by norm_num))]
  let u : potentials := ⟨φ ∘ Ψ,c.comp p,k.comp_homeomorph Ψ⟩
  refine Eq.trans ?_ ((sol (testVector U u)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [testVector_ae U u] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [testVector_ae U u] with x hx
    rw [hx]

private theorem integrable_pair {Y : Space → Space} (cy : ContinuousOn Y (closure U ∩ tsupport φ))
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    IntegrableOn (fun x => ⟪Y x,gradient φ x⟫) U := by
  have cg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv (by norm_num))
  have kg : Function.support (fun x => ⟪Y x,gradient φ x⟫) ⊆ tsupport φ := by
    intro x hx
    contrapose hx
    have h := notMem_tsupport_iff_eventuallyEq.mp hx
    simp [Function.mem_support,_root_.gradient,h.fderiv_eq,Pi.zero_def]
  have h : ContinuousOn (fun x => ⟪Y x,gradient φ x⟫)
      (closure U ∩ tsupport φ) :=
    cy.inner cg.continuousOn
  have i := h.integrableOn_compact (μ := volume) (k.isCompact.inter_left isClosed_closure)
  unfold IntegrableOn at i
  rw [inter_comm,← Measure.restrict_restrict k.isCompact.measurableSet] at i
  have j := (integrable_indicator_iff k.isCompact.measurableSet).mpr i
  rw [indicator_eq_self.mpr kg] at j
  exact j.mono_measure (Measure.restrict_mono subset_closure le_rfl)

open scoped ShapeCoefficient

/-- The physical field has the same weak divergence and boundary flux as the
reference field, tested against the pulled-back scalar. -/
theorem total_flux (e : ∀ y, Ψ y = y + D t y) (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) (mu : MeasurableSet U)
    (cb : ContinuousOn B (closure U ∩ tsupport (φ ∘ Ψ))) {M : ShapeCoefficient} (em : ∀ y, M y = metric D t y)
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ)
    {v : gradientSpace U} (sol : WeakCorrection D U B t v) :
    (∫ y in Ψ '' U, ⟪transported Ψ (B + v.val) y,gradient φ y⟫) =
    ∫ x in U, ⟪B x,gradient (φ ∘ Ψ) x⟫ := by
  have cp := c.comp p
  have kp := k.comp_homeomorph Ψ
  have cm : Continuous (metric D t) := by rw [← funext em]; exact M.continuous
  have ib := integrable_pair cb cp kp
  have im := integrable_pair (cm.continuousOn.clm_apply cb) cp kp
  have iv : IntegrableOn (fun x => ⟪metric D t x (v.val x),gradient (φ ∘ Ψ) x⟫) U := by
    let u : potentials := ⟨φ ∘ Ψ,cp,kp⟩
    apply (L2.integrable_inner (𝕜 := ℝ) (multiplier U M v.val) (testVector U u).val).congr
    filter_upwards [multiplier_apply M v.val,testVector_ae U u] with y h₁ h₂
    rw [h₁,h₂,em]
  have eq := correction_flux D e p inv mu c k sol
  rw [div_transport D e p inv mu (c.of_le (by norm_num))] at eq ⊢
  simp only [inner_sub_left] at eq
  simp only [Pi.add_apply,map_add,inner_add_left]
  rw [integral_add im iv,eq,integral_sub ib im,add_sub_cancel]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
