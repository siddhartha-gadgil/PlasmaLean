/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftEnergy
public import PlasmaLean.Design.CircularMovingSmoothLiftSquare
public import PlasmaLean.Design.CircularMovingSmoothLiftBand

/-! # Weighted lift estimates on the curved collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff


open Frequency CurvedFace


/-- Pointwise estimate uniform in the multiplier whenever its C¹ norm is controlled. -/
theorem weighted_motion_point {m : Plane → Space} (cm : ContDiff ℝ 1 m)
    {F : ℝ → Plane → ℂ} (cf : ContDiff ℝ 1 (Function.uncurry F))
    {M : ℝ} (p : BoxPoint) (hm : ‖m p.2‖ ≤ M) (hd : ‖fderiv ℝ m p.2‖ ≤ M) :
    let U := fun v : BoxPoint => (F v.1 v.2).re • m v.2
    ‖fderiv ℝ U p‖^2 + ‖U p‖^2 ≤ 6 * M^2 * boxFirst F p := by
  let L := Complex.reCLM
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by simpa [L] using Complex.abs_re_le_norm z
  let u : BoxPoint → Space := m ∘ Prod.snd
  let v := L ∘ Function.uncurry F
  have du := ((cm.differentiable one_ne_zero p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt)
  have dv := L.hasFDerivAt.comp p (cf.differentiable one_ne_zero p).hasFDerivAt
  have hv : ‖v p‖ ≤ ‖F p.1 p.2‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  have hu : ‖u p‖ ≤ M := hm
  have pm := (norm_nonneg _).trans hm
  let G := fderiv ℝ (Function.uncurry F) p
  have bu : ‖fderiv ℝ u p‖ ≤ M := by
    unfold u
    rw [du.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hd)
  have bv : ‖fderiv ℝ v p‖ ≤ ‖G‖ := by
    unfold v
    rw [dv.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  have bd : ‖fderiv ℝ (v • u) p‖ ≤ ‖F p.1 p.2‖ * M + ‖G‖ * M := by
    rw [fderiv_smul (show DifferentiableAt ℝ v p from dv.differentiableAt)
      (show DifferentiableAt ℝ u p from du.differentiableAt)]
    apply (norm_add_le _ _).trans
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add (mul_le_mul hv bu (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul bv hu (norm_nonneg _) (norm_nonneg _))
  change ‖fderiv ℝ (v • u) p‖^2 + ‖v p • u p‖^2 ≤ _
  rw [norm_smul]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) bd 2)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul hv hu (norm_nonneg _) (norm_nonneg _)) 2)).trans ?_
  have e : (‖F p.1 p.2‖ + ‖G‖)^2 + ‖F p.1 p.2‖^2 ≤ 6 * boxFirst F p := by
    unfold boxFirst
    change _ ≤ 6 * (‖G (1,0)‖^2 + ‖G (0,1,0)‖^2 + ‖G (0,0,1)‖^2 + _)
    nlinarith only [box_opNorm_sq G,sq_nonneg (‖F p.1 p.2‖-‖G‖),sq_nonneg ‖F p.1 p.2‖]
  linear_combination M^2 * e

/-- A curved displacement estimate, uniform over angular weights bounded in C¹. -/
theorem CurvedFace.weighted_motion (i : CurvedFace) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d < δ →
    ∀ U : Space → Space, ContDiff ℝ 1 U →
    (∀ y, y ∉ i.tube '' cellBand (d/2) → U y = 0) →
    ∀ m : Plane → Space, ContDiff ℝ 1 m →
    ∀ M : ℝ, (∀ q ∈ angularCell, ‖m q‖ ≤ M ∧ ‖fderiv ℝ m q‖ ≤ M) →
    ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 1 (Function.uncurry F) → Integrable (cylinderFirst F) →
    (∀ r, |r| ≤ d → ∀ q, U (i.tube (r,q)) = (F r q).re • m q) →
    motionEnergy U ≤ C * M^2 * ∫ t, cylinderFirst F t := by
  obtain ⟨δ,A,pδ,pA,transfer⟩ := i.motion_transfer
  refine ⟨δ,A * (6 * (2*π)^2),pδ,by positivity,?_⟩
  intro d pd hd U cu zero m cm M hm F cf ig eq
  let V := fun p : BoxPoint => (F p.1 p.2).re • m p.2
  have cv : ContDiff ℝ 1 V :=
    (Complex.reCLM.contDiff.comp cf).smul (cm.comp contDiff_snd)
  have cp := compact_cellBand (d/2)
  have cg := ((cv.continuous_fderiv one_ne_zero).norm.pow 2).add (cv.continuous.norm.pow 2)
  have b : (∫ p in cellBand (d/2), ‖fderiv ℝ V p‖^2 + ‖V p‖^2) ≤
      6 * M^2 * ∫ p in cellBand (d/2), boxFirst F p := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (cg.continuousOn.integrableOn_compact cp)
      ((continuous_const.mul (boxFirst_continuous cf)).continuousOn.integrableOn_compact cp)
      cp.measurableSet
    exact fun p hp => weighted_motion_point cm cf p (hm p.2 hp.2).1 (hm p.2 hp.2).2
  refine (transfer d pd hd U cu zero V cv eq).trans ?_
  refine (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (box_cylinder_le cf ig _) (by positivity))) pA.le).trans ?_
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist
