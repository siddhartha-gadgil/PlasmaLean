/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutEquivalence

/-! # Energy bound for the pushforward of a square integrable field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

theorem push_norm {D : Set Space} (cp : IsCompact D) (Φ : Space ≃ₜ Space) (Y : Space → Space)
    (reg : ContDiff ℝ 1 Φ) (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0)
    (mem : MemLp Y 2 (volume.restrict D)) {K : ℝ}
    (bd : ∀ x ∈ D, ∀ w : Space, ‖fderiv ℝ Φ x w‖^2 ≤ K * |(fderiv ℝ Φ x).det| * ‖w‖^2) :
    MemLp (pushField Φ Y) 2 (volume.restrict (Φ '' D)) ∧
      (∫ y in Φ '' D, ‖pushField Φ Y y‖^2) ≤ K * ∫ x in D, ‖Y x‖^2 := by
  let J := fun x => |(fderiv ℝ Φ x).det|
  let T := fun x => pushField Φ Y (Φ x)
  have der (x) (_ : x ∈ D) := (reg.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
    (s := D)
  have c := reg.continuous_fderiv one_ne_zero
  have cj : Continuous J := (ContinuousLinearMap.continuous_det.comp c).abs
  have mt : AEStronglyMeasurable T (volume.restrict D) := by
    have mm := (show Continuous (fun p : Space × Space => fderiv ℝ Φ p.1 p.2) from
      (c.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk mem.aestronglyMeasurable)
    have mj : AEStronglyMeasurable (fun x => (J x)⁻¹) (volume.restrict D) :=
      (cj.continuousOn.inv₀ (fun x hx => abs_ne_zero.mpr (nz x hx))).aestronglyMeasurable cp.measurableSet
    simp only [T,pushField,Homeomorph.symm_apply_apply]
    exact mj.smul mm
  have le (x) (hx : x ∈ D) : J x * ‖T x‖^2 ≤ K * ‖Y x‖^2 := by
    have e := bd x hx (Y x)
    rw [← push_law Y nz x hx, norm_smul, Real.norm_eq_abs, abs_abs,mul_pow] at e
    apply le_of_mul_le_mul_left _ (show 0 < J x from abs_pos.mpr (nz x hx))
    unfold J T
    nlinarith only [e]
  have ik : Integrable (fun x => K * ‖Y x‖^2) (volume.restrict D) :=
    ((memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem).const_mul K
  have it : Integrable (fun x => J x * ‖T x‖^2) (volume.restrict D) := by
    apply ik.mono' (cj.aestronglyMeasurable.mul (mt.norm.pow 2))
    filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
    change ‖J x * ‖T x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ J x from abs_nonneg _) (sq_nonneg _))]
    exact le x hx
  have ip : IntegrableOn (pushField Φ Y) (Φ '' D) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume cp.measurableSet der Φ.injective.injOn]
    apply ((cj.continuousOn.integrableOn_compact cp).add it).mono' (cj.aestronglyMeasurable.smul mt)
    filter_upwards with x
    change ‖J x • T x‖ ≤ J x + J x * ‖T x‖^2
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ J x from abs_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ J x from abs_nonneg _) (sq_nonneg (‖T x‖ - 1/2)),
      show 0 ≤ J x from abs_nonneg _]
  constructor
  · apply (memLp_two_iff_integrable_sq_norm ip.aestronglyMeasurable).mpr
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume cp.measurableSet der
      Φ.injective.injOn (fun y => ‖pushField Φ Y y‖^2)).mpr it
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet der Φ.injective.injOn,
      ← integral_const_mul]
    exact integral_mono_ae it ik ((ae_restrict_mem cp.measurableSet).mono le)

end Persist

end PlasmaLean.Circular.Construction.Flow
