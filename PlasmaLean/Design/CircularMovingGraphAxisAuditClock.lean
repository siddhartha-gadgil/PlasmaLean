/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditPair

/-! # A global field-line clock for a bounded azimuthal speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

/-- The travel-time integral for a bounded, strictly positive speed is a
global coordinate. Only an upper speed bound is needed for completeness. -/
theorem clock {w : ℝ → ℝ} (c : Continuous w) (p : ∀ t, 0 < w t)
    {M : ℝ} (bd : ∀ t, w t ≤ M) :
    ∃ u : ℝ ≃o ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (w (u t)) t := by
  let F := fun t : ℝ => ∫ x in (0:ℝ)..t, (w x)⁻¹
  have z : F 0 = 0 := by simp [F]
  have d (t : ℝ) : HasDerivAt F (w t)⁻¹ t :=
    ((c.inv₀ (fun x => (p x).ne')).integral_hasStrictDerivAt 0 t).hasDerivAt
  have df : Differentiable ℝ F := fun x => (d x).differentiableAt
  have pm : 0 < M⁻¹ := inv_pos.mpr ((p 0).trans_le (bd 0))
  have le (t : ℝ) : M⁻¹ ≤ deriv F t := by
    rw [(d t).deriv]
    simpa only [one_div] using one_div_le_one_div_of_le (p t) (bd t)
  have hi : Tendsto F atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop pm)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa only [sub_zero,z,id_eq] using mul_sub_le_image_sub_of_le_deriv df le hx
  have lo : Tendsto F atBot atBot := by
    apply tendsto_atBot_mono' _ _ (tendsto_id.const_mul_atBot pm)
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simpa only [zero_sub,z,mul_neg,neg_le_neg_iff,id_eq] using
      mul_sub_le_image_sub_of_le_deriv df le hx
  have mono : StrictMono F := strictMono_of_deriv_pos fun t => pm.trans_le (le t)
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F mono (df.continuous.surjective hi lo)
  refine ⟨e.symm, e.symm_apply_eq.mpr z.symm, ?_⟩
  intro t
  have inv := HasDerivAt.of_local_left_inverse (e.symm.continuous.continuousAt (x := t))
    (d (e.symm t)) (inv_ne_zero (p _).ne') (Eventually.of_forall e.apply_symm_apply)
  simpa only [inv_inv] using inv

/-- The angle can be run in either orientation and never stops. -/
theorem signed_clock {w : ℝ → ℝ} (c : Continuous w) (ne : ∀ t, w t ≠ 0)
    {M : ℝ} (bd : ∀ t, |w t| ≤ M) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ (∀ t, HasDerivAt u (w (u t)) t) ∧
      ((0 < w 0 ∧ StrictMono u ∧ Tendsto u atTop atTop ∧ Tendsto u atBot atBot) ∨
       (w 0 < 0 ∧ StrictAnti u ∧ Tendsto u atTop atBot ∧ Tendsto u atBot atTop)) := by
  obtain ⟨g,z,d⟩ := clock c.abs (fun x => abs_pos.mpr (ne x)) bd
  have nz : 0 ∉ range w := fun ⟨x,hx⟩ => ne x hx
  rcases lt_or_gt_of_ne (ne 0) with a|a
  · have neg (x) : w x < 0 := lt_of_not_ge fun h =>
      nz (intermediate_value_univ 0 x c ⟨a.le,h⟩)
    refine ⟨fun t => g (-t),by simpa using z,?_,.inr ⟨a,fun _ _ h => g.strictMono
      (neg_lt_neg h),g.tendsto_atBot.comp tendsto_neg_atTop_atBot,
      g.tendsto_atTop.comp tendsto_neg_atBot_atTop⟩⟩
    intro t
    have h := (d (-t)).comp t (hasDerivAt_id t).neg
    simp only [Function.comp_def,mul_neg_one,abs_of_neg (neg _),neg_neg] at h
    exact h
  · have pos (x) : 0 < w x := lt_of_not_ge fun h =>
      nz (intermediate_value_univ x 0 c ⟨h,a.le⟩)
    exact ⟨g,z,fun t => by simpa only [abs_of_pos (pos _)] using d t,
      .inl ⟨a,g.strictMono,g.tendsto_atTop,g.tendsto_atBot⟩⟩

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
