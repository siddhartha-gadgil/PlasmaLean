/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalWeak

/-! # Weak closedness and angular differentiation of covectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

/-- Compactly supported continuous coefficients pair integrably with L² gradients. -/
theorem integrable_pair {Z : Space → Space} (c : Continuous Z) (k : HasCompactSupport Z)
    (v : gradientSpace U) : IntegrableOn (fun x => ⟪Z x,v.val x⟫) U := by
  have m : MemLp Z 2 (volume.restrict U) := c.memLp_of_hasCompactSupport k
  apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp Z) v.val).congr
  filter_upwards [m.coeFn_toLp] with x h
  rw [h]

/-- Every element of the completed gradient space is weakly curl-free. -/
theorem weak_curl {Z : Space → Space} (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z)
    (sub : tsupport Z ⊆ U) (v : gradientSpace U) :
    (∫ x in U, ⟪fieldCurl Z x,v.val x⟫) = 0 := by
  have cc : Continuous (fieldCurl Z) := by
    have da := c.continuous_fderiv one_ne_zero
    unfold fieldCurl curlOp
    fun_prop
  have kc : HasCompactSupport (fieldCurl Z) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  rw [← volumeLoad_pair cc kc]
  refine (testMap_dense U).induction_on (p := fun u => ⟪volumeLoad U cc kc,u⟫ = 0) v
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
  intro u
  obtain ⟨cg,z⟩ := gradient_test (test_regularity u).1
  let W := fun x => cross (Z x) (gradient u.val x)
  have cw : ContDiff ℝ 1 W := (crossBilinear.contDiff.comp c).clm_apply cg
  have zw (x) (hx : x ∉ tsupport Z) : W x = 0 := by
    simp [W,image_eq_zero_of_notMem_tsupport hx,cross_zero_left'']
  have kw : HasCompactSupport W := hasCompactSupport_of_vanish k.isCompact zw
  rw [volumeLoad_test]
  have eq (x) : ⟪fieldCurl Z x,gradient u.val x⟫ = fieldDiv W x := by
    rw [show fieldDiv W x = _ from CurvedFace.curl_div_pair c cg x,
      show fieldCurl (gradient u.val) x = 0 from z x,inner_zero_left,sub_zero]
  simp_rw [eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    fieldDiv_vanish (isClosed_tsupport Z) zw x (mt (@sub x) hx)),integral_fieldDiv_eq_zero cw kw]

/-- The transport term in the formal adjoint of the angular derivative of a one-form. -/
def transportTest (Z : Space → Space) (x : Space) :=
  fieldDiv P.generator x • Z x + fderiv ℝ Z x (P.generator x) -
    fderiv ℝ P.generator x (Z x)

theorem transportTest_cont {Z : Space → Space} (c : ContDiff ℝ 1 Z) :
    Continuous (P.transportTest Z) := by
  have g : ContDiff ℝ 1 P.generator := P.generator_regular.of_le (by simp)
  exact (((continuous_fieldDiv g).smul c.continuous).add
    ((c.continuous_fderiv one_ne_zero).clm_apply g.continuous)).sub
    ((g.continuous_fderiv one_ne_zero).clm_apply c.continuous)

private theorem cross_diff (Z : Space → Space) (c : ContDiff ℝ 1 Z) (x : Space) :
    fieldCurl (fun y => cross (P.generator y) (Z y)) x =
      fieldDiv Z x • P.generator x - P.transportTest Z x := by
  have h := crossBilinear.hasFDerivAt_of_bilinear
    (P.generator_regular.differentiable (by simp) x).hasFDerivAt
    (c.differentiable one_ne_zero x).hasFDerivAt
  change fieldCurl (fun y => crossBilinear (P.generator y) (Z y)) x = _
  have exp (L : Space →L[ℝ] Space) (u : Space) :
      L u = u 0 • L (coordVec 0) + u 1 • L (coordVec 1) + u 2 • L (coordVec 2) := by
    conv_lhs => rw [show u = u 0 • coordVec 0 + u 1 • coordVec 1 + u 2 • coordVec 2 by
      ext i; fin_cases i <;> simp]
    simp only [map_add,map_smul]
  rw [fieldCurl,h.fderiv,transportTest,exp (fderiv ℝ Z x) (P.generator x),
    exp (fderiv ℝ P.generator x) (Z x)]
  ext i
  fin_cases i <;> simp [curlOp,ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply,ContinuousLinearMap.compL_apply,
    crossBilinear_apply,cross,crossProduct,fieldDiv,divOp,Fin.sum_univ_three] <;> ring

/-- The strong orbit derivative agrees with the distributional Lie derivative. -/
theorem weak_transport (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    {Z : Space → Space} (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z) (sub : tsupport Z ⊆ U)
    {v w : gradientSpace U} (hv : HasDerivAt (fun t => P.pullGradient U t v) w 0) :
    (∫ x in U, ⟪P.transportTest Z x,v.val x⟫) = -(∫ x in U, ⟪Z x,w.val x⟫) := by
  let Y := fun x => cross (P.generator x) (Z x)
  have cy : ContDiff ℝ 1 Y :=
    (crossBilinear.contDiff.comp (P.generator_regular.of_le (by simp))).clm_apply c
  have sy : tsupport Y ⊆ tsupport Z := by
    apply closure_mono
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear _ (Z x) = 0
    rw [hx,map_zero]
  have kr : HasCompactSupport (P.transportTest Z) := by
    apply HasCompactSupport.of_support_subset_isCompact k.isCompact
    intro x hx
    by_contra h
    have z := notMem_tsupport_iff_eventuallyEq.mp h
    exact hx (by simp [transportTest,show Z x = 0 from z.self_of_nhds,z.fderiv_eq,Pi.zero_def])
  have h := weak_curl cy (k.of_isClosed_subset (isClosed_tsupport Y) sy) (sy.trans sub) v
  have e (x) : ⟪fieldCurl Y x,v.val x⟫ =
      ⟪(fieldDiv Z • P.generator) x,v.val x⟫ - ⟪P.transportTest Z x,v.val x⟫ := by
    rw [show fieldCurl Y x = _ from P.cross_diff Z c x,inner_sub_left]
    rfl
  simp_rw [e] at h
  rw [integral_sub (integrable_pair ((continuous_fieldDiv c).smul P.generator_regular.continuous)
      (div_support k).smul_right v) (integrable_pair (P.transportTest_cont c) kr v),
    sub_eq_zero] at h
  rw [← h,P.weak_contraction mu inv c k sub hv,neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_smul_left _ _ _

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
