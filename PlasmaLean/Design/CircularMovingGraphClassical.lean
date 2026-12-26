/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PlasmaLean.Design.CircularMovingGraphWeakShape

/-! # Classical equations for representatives of weak harmonic fields -/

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

theorem test_zero_closure {f : Space → ℝ} (c : Continuous f)
    (test : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, φ x * f x) = 0) : EqOn f 0 (closure (interior U)) := by
  have ae : f =ᵐ[volume.restrict (interior U)] 0 := by
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (c.locallyIntegrable.locallyIntegrableOn _)
    intro φ cp kp sub
    have su := sub.trans (interior_subset (s := U))
    simpa only [smul_eq_mul,setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := U) (f := fun x => φ x * f x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@su x) hx),zero_mul])] using
      test φ (cp.of_le (by simp)) kp su
  exact (Measure.eqOn_open_of_ae_eq ae isOpen_interior c.continuousOn
    continuous_const.continuousOn).closure c continuous_const

theorem rep_div
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (c : ContDiff ℝ 1 W) (eq : v.val =ᵐ[volume.restrict U] W) :
    EqOn (fieldDiv W) 0 (closure (interior U)) := by
  apply test_zero_closure (continuous_fieldDiv c)
  intro φ cp kp sub
  have a := div φ cp kp sub
  simp only [ContinuousLinearMap.id_apply,mul_zero,integral_zero,neg_zero] at a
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
    filter_upwards [eq] with x hx
    rw [hx,inner_gradient_left,show fieldDiv Z x = _ from
      fieldDiv_smul (cp.differentiable (by norm_num) x) (c.differentiable one_ne_zero x),
      add_sub_cancel_right]
    rfl
  rw [integral_sub iz jf,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => fieldDiv_vanish (isClosed_tsupport φ) z x (mt (@sub x) hx)),
    integral_fieldDiv_eq_zero cz (hasCompactSupport_of_vanish kp.isCompact z),zero_sub,
    neg_eq_zero] at j
  exact j

theorem rep_curl (c : ContDiff ℝ 1 W) (eq : v.val =ᵐ[volume.restrict U] W) :
    EqOn (fieldCurl W) 0 (closure (interior U)) := by
  have cc : Continuous (fieldCurl W) := by
    have da := c.continuous_fderiv one_ne_zero
    unfold fieldCurl curlOp
    fun_prop
  intro x hx
  apply ext_inner_right ℝ
  intro e
  rw [Pi.zero_apply,inner_zero_left]
  refine test_zero_closure (cc.inner (continuous_const (y := e))) ?_ hx
  intro φ cp kp sub
  let A := fun y => φ y • e
  have ca : ContDiff ℝ 1 A :=
    (cp.of_le (by norm_num) : ContDiff ℝ 1 φ).smul contDiff_const
  have off (y) (hy : y ∉ tsupport φ) : A y = 0 := by
    simp [A,image_eq_zero_of_notMem_tsupport hy]
  have sa : tsupport A ⊆ tsupport φ :=
    closure_minimal (fun y hy => Classical.byContradiction fun no => hy (off y no)) (isClosed_tsupport _)
  have a := weak_curl ca (hasCompactSupport_of_vanish kp.isCompact off) (sa.trans sub) v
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
    rw [hy,show fieldDiv Z y = _ from curl_div_pair ca c y,
      show ⟪fieldCurl W y,A y⟫ = _ from inner_smul_right (𝕜 := ℝ) (fieldCurl W y) e (φ y),
      sub_add_cancel]
  rw [integral_add iz jf,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => fieldDiv_vanish (isClosed_tsupport φ) z y (mt (@sub y) hy)),
    integral_fieldDiv_eq_zero cz (hasCompactSupport_of_vanish kp.isCompact z),zero_add] at j
  exact j

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
