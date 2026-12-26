/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedDerivative

/-! # The divergence equation for an angular orbit derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




variable (P : AmbientShift) {U : Set Space} (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U)


/-- First variation of the translated elliptic coefficient. -/
def metricJet : ShapeCoefficient := deriv P.metricField 0

theorem metricJet_regular : ContDiff ℝ ∞ (⇑P.metricJet) := by
  have e (x : Space) : P.metricJet x =
      fderiv ℝ (Function.uncurry P.metric) (0,x) (1,0) := by
    let ev : ShapeCoefficient →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
    have a := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((P.metricField_smooth.differentiable (by simp) 0).hasDerivAt)
    have b := (P.metric_smooth.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
    change HasDerivAt (fun t => P.metricField t x) (P.metricJet x) 0 at a
    simp_rw [P.metricField_apply] at a
    exact a.unique b
  rw [show ⇑P.metricJet = _ from funext e]
  exact ((P.metric_smooth.fderiv_right (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem metricOperator_rate :
    HasDerivAt (P.metricOperator U)
      (GraphMetric.compress U (fun _ : ℝ => P.metricJet) 0) 0 := by
  let A := (gradientSpace U).orthogonalProjectionOnto
  let B := (gradientSpace U).subtypeL
  have d := (multiplier U).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((P.metricField_smooth.differentiable (by simp) 0).hasDerivAt)
  have h := (hasDerivAt_const (0:ℝ) A).clm_comp (d.clm_comp (hasDerivAt_const (0:ℝ) B))
  simp only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,zero_add,add_zero] at h
  exact h

theorem compress_test_left (A : ShapeCoefficient) (v : gradientSpace U) (u : potentials) :
    ⟪GraphMetric.compress U (fun _ : ℝ => A) 0 v,testMap U u⟫ =
      ∫ x in U, ⟪gradient u.val x,A x (v.val x)⟫ := by
  change ⟪(gradientSpace U).orthogonalProjectionOnto (multiplier U A v.val),testVector U u⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply A v.val,testVector_ae U u] with x h k
  rw [h,k,real_inner_comm]

theorem pair_test_left (v : gradientSpace U) (u : potentials) :
    ⟪v,testMap U u⟫ = ∫ x in U, ⟪gradient u.val x,v.val x⟫ := by
  change ⟪v.val,(testVector U u).val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testVector_ae U u] with x h
  rw [h,real_inner_comm]

private theorem zero_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {V : ℝ → E} {v w u : E}
    (m : HasDerivAt M D 0) (mv : HasDerivAt V w 0)
    (m0 : M 0 = ContinuousLinearMap.id ℝ E) (v0 : V 0 = v)
    (zero : ∀ t, ⟪M t (V t),u⟫ = 0) : ⟪w,u⟫ + ⟪D v,u⟫ = 0 := by
  have h := (m.clm_apply mv).inner ℝ (hasDerivAt_const (0:ℝ) u)
  rw [m0,v0,ContinuousLinearMap.id_apply,inner_zero_right,zero_add,inner_add_left,add_comm] at h
  exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall zero))

include mu inv

private theorem shift_div_zero {v : gradientSpace U}
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (u : potentials) (sub : tsupport u.val ⊆ U) (t : ℝ) :
    ⟪P.metricOperator U t (P.pullGradient U t v),testMap U u⟫ = 0 := by
    rw [← P.translatedOperator_id mu inv,P.translated_equation mu inv (f := v) rfl,
      translatedLoad,ContinuousLinearMap.adjoint_inner_left,P.pullGradient_test mu inv,
      pair_test_left]
    let b := P.pullTest (-t) u
    have m : tsupport b.val ⊆ U := by
      have closed : IsClosed ((P.move (-t)) ⁻¹' tsupport u.val) :=
        (isClosed_tsupport u.val).preimage (P.regular _).continuous
      have j : tsupport b.val ⊆ (P.move (-t)) ⁻¹' tsupport u.val :=
        closure_minimal (fun x hx => subset_closure (show P.move (-t) x ∈ Function.support u.val from hx))
          closed
      intro x hx
      have ex : P.move (-t) x ∈ U := sub (j hx)
      have h := mem_image_of_mem (P.move t) ex
      rwa [inv,← P.add,add_neg_cancel,P.zero] at h
    simpa only [ContinuousLinearMap.id_apply,mul_zero,integral_zero,neg_zero] using
      div b.val (test_regularity b).1 (test_regularity b).2 m

/-- Differentiating the translated weak equation yields an inhomogeneous divergence
constraint. Its source is the first metric variation applied to the original field. -/
theorem orbit_div {v w : gradientSpace U}
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    {φ : Space → ℝ} (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (sub : tsupport φ ⊆ U) :
    (∫ x in U, ⟪gradient φ x,w.val x⟫) +
      (∫ x in U, ⟪gradient φ x,P.metricJet x (v.val x)⟫) = 0 := by
  let u : potentials := ⟨φ,c,k⟩
  have zero := P.shift_div_zero mu inv div u sub
  have e : P.pullGradient U 0 v = v := by rw [P.pullGradient_zero mu inv]; rfl
  have z := zero_eq (P.metricOperator_rate (U := U)) hw (P.metricOperator_zero U) e zero
  rw [pair_test_left w u,compress_test_left P.metricJet v u] at z
  exact z

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
