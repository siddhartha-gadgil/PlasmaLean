/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PlasmaLean.Design.CircularMovingGraphLocalVector
public import PlasmaLean.Design.CircularMovingGraphClassical

/-! # Classical vacuum equations on a physical recovery window -/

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
open Fields.QSRank AmbientShift
open scoped RealInnerProductSpace ContDiff
variable {U : Set Space} {W : Space → Space} {v : gradientSpace U}


variable {K S : Set Space} {Y : Space → Space}

private theorem local_test_zero {D : Set Space} (op : IsOpen D) (inc : D ⊆ U)
    {f : Space → ℝ} (c : Continuous f)
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x in U, φ x * f x) = 0) : EqOn f 0 D := by
  have ae : f =ᵐ[volume.restrict D] 0 := by
    apply (ae_restrict_iff' op.measurableSet).mpr
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (c.locallyIntegrable.locallyIntegrableOn _)
    intro φ cp kp sub
    have su := sub.trans inc
    simpa only [smul_eq_mul,setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := U) (f := fun x => φ x * f x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@su x) hx),zero_mul])] using
      test φ (cp.of_le (by simp)) kp sub
  exact Measure.eqOn_open_of_ae_eq ae op c.continuousOn continuous_const.continuousOn

theorem Recovered.vacuum (h : Recovered U S Y) (nf : NoFlux U K Y)
    (curl : ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
      tsupport A ⊆ interior U ∩ interior S ∩ K → (∫ x in U, ⟪fieldCurl A x,Y x⟫) = 0) :
    ∃ W : Space → Space, ContDiff ℝ 2 W ∧ (∀ᵐ x ∂volume.restrict U, x ∈ S → W x = Y x) ∧
      VacuumField (interior U ∩ interior S ∩ interior K) W ∧ NoFlux U (interior S ∩ interior K) W := by
  obtain ⟨W,cw,eq⟩ := h
  have c : ContDiff ℝ 1 W := cw.of_le (by norm_num)
  have no : NoFlux U (interior S ∩ interior K) W := by
    intro φ cp kp sub
    refine Eq.trans (integral_congr_ae ?_) (nf φ cp kp (fun _ m => interior_subset (sub m).2))
    filter_upwards [eq] with x hx
    by_cases m : x ∈ tsupport φ
    · rw [hx (interior_subset (sub m).1)]
    have g : gradient φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun a => m (grad_test_support (fun _ h => h) a))
    rw [g,inner_zero_right,inner_zero_right]
  let D := interior U ∩ interior S ∩ interior K
  have op : IsOpen D := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  have inc : D ⊆ U := fun _ m => interior_subset m.1.1
  refine ⟨W,cw,eq,⟨op,cw.contDiffOn,?_,?_⟩,no⟩
  · refine local_test_zero op inc (continuous_fieldDiv c) ?_
    intro φ cp kp sub
    have a := no φ cp kp (fun _ m => ⟨(sub m).1.2,(sub m).2⟩)
    let Z := fun x => φ x • W x
    have cz : ContDiff ℝ 1 Z := (cp.of_le (by norm_num) : ContDiff ℝ 1 φ).smul c
    have z (x) (hx : x ∉ tsupport φ) : Z x = 0 := by
      simp [Z,image_eq_zero_of_notMem_tsupport hx]
    have iz := (integrable_fieldDiv cz kp.isCompact z).integrableOn (s := U)
    have jf : IntegrableOn (fun x => φ x * fieldDiv W x) U :=
      ((cp.continuous.mul (continuous_fieldDiv c)).integrable_of_hasCompactSupport
        kp.mul_right).integrableOn
    have j : (∫ x in U, fieldDiv Z x - φ x * fieldDiv W x) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) a
      filter_upwards with x
      rw [real_inner_comm,inner_gradient_left,show fieldDiv Z x = _ from
        fieldDiv_smul (cp.differentiable (by norm_num) x) (c.differentiable one_ne_zero x),
        add_sub_cancel_right]
      rfl
    rw [integral_sub iz jf,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => fieldDiv_vanish (isClosed_tsupport φ) z x (fun m => hx (inc (sub m)))),
      integral_fieldDiv_eq_zero cz (hasCompactSupport_of_vanish kp.isCompact z),zero_sub,
      neg_eq_zero] at j
    exact j
  · have cc : Continuous (fieldCurl W) := by
      have da := c.continuous_fderiv one_ne_zero
      unfold fieldCurl curlOp
      fun_prop
    intro x hx
    apply ext_inner_right ℝ
    intro e
    rw [inner_zero_left]
    refine local_test_zero op inc (cc.inner (continuous_const (y := e))) ?_ hx
    intro φ cp kp sub
    let A := fun y => φ y • e
    have ca : ContDiff ℝ 1 A :=
      (cp.of_le (by norm_num) : ContDiff ℝ 1 φ).smul contDiff_const
    have off (y) (hy : y ∉ tsupport φ) : A y = 0 := by
      simp [A,image_eq_zero_of_notMem_tsupport hy]
    have sa : tsupport A ⊆ tsupport φ :=
      closure_minimal (fun y hy => Classical.byContradiction fun no => hy (off y no)) (isClosed_tsupport _)
    have a := curl A (cp.smul contDiff_const) (hasCompactSupport_of_vanish kp.isCompact off)
      (fun _ m => ⟨(sub (sa m)).1,interior_subset (sub (sa m)).2⟩)
    let Z := fun y => cross (A y) (W y)
    have cz : ContDiff ℝ 1 Z := (crossBilinear.contDiff.comp ca).clm_apply c
    have z (y) (hy : y ∉ tsupport φ) : Z y = 0 := by simp [Z,off y hy,cross_zero_left'']
    have iz := (integrable_fieldDiv cz kp.isCompact z).integrableOn (s := U)
    have jf : IntegrableOn (fun y => φ y * ⟪fieldCurl W y,e⟫) U :=
      ((cp.continuous.mul (cc.inner continuous_const)).integrable_of_hasCompactSupport
        kp.mul_right).integrableOn
    have j : (∫ y in U, fieldDiv Z y + φ y * ⟪fieldCurl W y,e⟫) = 0 := by
      refine Eq.trans (integral_congr_ae ?_) a
      filter_upwards [eq] with y hy
      have he : ⟪fieldCurl A y,W y⟫ = ⟪fieldCurl A y,Y y⟫ := by
        by_cases m : y ∈ tsupport A
        · rw [hy (interior_subset (sub (sa m)).1.2)]
        have d := notMem_tsupport_iff_eventuallyEq.mp m
        simp [fieldCurl,d.fderiv_eq,Pi.zero_def,curlOp,PiLp.inner_apply,Fin.sum_univ_three]
      rw [show fieldDiv Z y = _ from curl_div_pair ca c y,
        show ⟪fieldCurl W y,A y⟫ = _ from inner_smul_right (𝕜 := ℝ) (fieldCurl W y) e (φ y),
        sub_add_cancel,he]
    rw [integral_add iz jf,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => fieldDiv_vanish (isClosed_tsupport φ) z y (fun m => hy (inc (sub m)))),
      integral_fieldDiv_eq_zero cz (hasCompactSupport_of_vanish kp.isCompact z),zero_add] at j
    exact j

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
