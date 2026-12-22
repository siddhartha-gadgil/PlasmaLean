/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalCut

/-! # No flux from infinity for a decaying solenoidal field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem flux_cont (i : CurvedFace) {Y : Space → Space} (cy : Continuous Y) :
    Continuous (flux i Y) := (jac_cont i.toClockFace).mul
      ((cy.comp i.ak.continuous).inner i.cn)

theorem decay_flux (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) {Y : Space → Space} (c : ContDiff ℝ 1 Y)
    (sol : ∀ x ∈ (core i.R i.z)ᶜ, fieldDiv Y x = 0)
    {s M : Space → ℝ} (cs : ContDiff ℝ 1 s) (dec : Tendsto s (cocompact Space) (𝓝 0))
    (nz : ∀ x, Y x ≠ 0 → 0 < s x)
    (pm : ∀ x, 0 ≤ M x) (im : IntegrableOn M (core i.R i.z)ᶜ)
    (bd : ∀ x ∈ (core i.R i.z)ᶜ, ‖fderiv ℝ s x (Y x)‖ ≤ s x * M x) :
    (∫ q, flux i Y q ∂cellMeasure) = 0 := by
  let F := fun (t : ℝ) (x : Space) => cutoff s t x • Y x
  have cf (t : ℝ) : ContDiff ℝ 1 (F t) := (cutoff_reg cs t).smul c
  have kf (t : ℝ) : HasCompactSupport (F t) := (cutoff_compact dec t).smul_right
  have der (t x) (hx : x ∈ (core i.R i.z)ᶜ) :
      fieldDiv (F t) x = fderiv ℝ (cutoff s t) x (Y x) := by
    change fieldDiv (fun y => cutoff s t y • Y y) x = _
    rw [fieldDiv_smul ((cutoff_reg cs t).differentiable one_ne_zero x)
      (c.differentiable one_ne_zero x),sol x hx,mul_zero,add_zero]
    rfl
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ev := ae_restrict_mem (μ := (volume : Measure Space)) op.measurableSet.compl
  obtain ⟨C,hc⟩ := ramp_deriv
  have lim : Tendsto (fun t => ∫ x in (core i.R i.z)ᶜ, fieldDiv (F t) x)
      atTop (𝓝 (∫ _ in (core i.R i.z)ᶜ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (im.const_mul C) ?_
    · exact Eventually.of_forall fun t => (continuous_fieldDiv (cf t)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t pt
      filter_upwards [ev] with x hx
      rw [der t x hx]
      exact cutoff_control cs hc (pm x) (bd x hx) pt
    · filter_upwards [ev] with x hx
      apply tendsto_const_nhds.congr'
      by_cases h : Y x = 0
      · exact Eventually.of_forall fun t => by simp [der t x hx,h]
      filter_upwards [cutoff_one cs.continuous (nz x h)] with t ht
      rw [der t x hx,ht.fderiv_eq,fderiv_const_apply]
      rfl
  have lim' : Tendsto (fun t => ∫ q, flux i (F t) q ∂cellMeasure)
      atTop (𝓝 (∫ q, flux i Y q ∂cellMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (cell_integrable (flux_cont i c.continuous).norm) ?_
    · exact Eventually.of_forall fun t => (flux_cont i (cf t).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun q => ?_
      have e : flux i (F t) q = cutoff s t (i.toTestFace.map q) * flux i Y q := by
        simp only [flux,F,real_inner_smul_left]
        ring
      rw [e,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bound _)
    · refine Eventually.of_forall fun q => tendsto_const_nhds.congr' ?_
      by_cases h : Y (i.toTestFace.map q) = 0
      · exact Eventually.of_forall fun t => by simp [flux,F,h]
      filter_upwards [cutoff_one cs.continuous (nz _ h)] with t ht
      simp [flux,F,ht.eq_of_nhds]
  simp only [integral_zero] at lim
  exact tendsto_nhds_unique lim' (lim.congr' (Eventually.of_forall fun t =>
    exterior_gauss i out axis cp (cf t) (kf t)))

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
