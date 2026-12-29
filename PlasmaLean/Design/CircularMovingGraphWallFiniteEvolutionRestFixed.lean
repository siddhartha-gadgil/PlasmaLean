/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestVolume

/-! # Zero total divergence for a field vanishing on the vessel exterior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Rest

variable {D W : Set Space} {V B : Space → Space}

theorem shifts (c : ContDiff ℝ 1 V) (k : HasCompactSupport V) (z : EqOn V 0 Wᶜ) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∃ Φ : Space ≃ₜ Space, ⇑Φ = id + r • V ∧ Φ '' W = W := by
  obtain ⟨M,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
  obtain ⟨κ,p,t⟩ := small_extension
  have a : ∀ᶠ r in 𝓝 (0:ℝ), ‖r‖ * M < κ :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using p))
  filter_upwards [a] with r hr
  have d := c.differentiable one_ne_zero
  obtain ⟨Φ,e⟩ := t univ (r • V) (by
    intro x _ y _
    rw [dist_eq_norm,dist_eq_norm]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (d w).const_smul r) (fun w _ => ?_) (mem_univ y) (mem_univ x)
    rw [fderiv_const_smul (d w),norm_smul]
    exact (mul_le_mul_of_nonneg_left (b w) (norm_nonneg _)).trans hr.le)
  have g : EqOn Φ id Wᶜ := by
    intro x hx
    rw [e _ (mem_univ x),Pi.smul_apply,z hx,Pi.zero_apply,smul_zero,add_zero]
    rfl
  have q : Φ '' Wᶜ = Wᶜ := by rw [g.image_eq,image_id]
  exact ⟨Φ,funext fun x => e x (mem_univ x),
    compl_injective (by rw [← image_compl_eq Φ.bijective,q])⟩

/-- We need no regularity of the vessel boundary. A small displacement
that vanishes on the exterior preserves the vessel exactly, so the
derivative of its volume vanishes. -/
theorem zero_div (cp : IsCompact (closure W)) (mw : MeasurableSet W)
    (c : ContDiff ℝ 1 V) (k : HasCompactSupport V) (z : EqOn V 0 Wᶜ) :
    (∫ x in W, fieldDiv V x) = 0 := by
  have e : (fun r => ∫ x in W, pathJac V r x) =ᶠ[𝓝 (0:ℝ)]
      fun _ => ∫ _ in W, (1:ℝ) := by
    filter_upwards [jac_pos cp c,shifts c k z] with r p a
    obtain ⟨Φ,h,g⟩ := a
    have d := c.differentiable one_ne_zero
    have f (x : Space) (_ : x ∈ W) : HasFDerivWithinAt Φ (fderiv ℝ Φ x) W x := by
      rw [h]
      exact (differentiableAt_id.add ((d x).const_smul r)).hasFDerivAt.hasFDerivWithinAt
    have q := integral_image_eq_integral_abs_det_fderiv_smul volume mw f
      Φ.injective.injOn (fun _ => (1:ℝ))
    rw [g] at q
    refine Eq.trans (setIntegral_congr_fun mw ?_) q.symm
    intro x hx
    have j : (fderiv ℝ Φ x).det = pathJac V r x := by
      rw [h,fderiv_add differentiableAt_id ((d x).const_smul r),fderiv_id,
        fderiv_const_smul (d x),pathJac]
    simp only [j,abs_of_pos (p x hx),smul_eq_mul,mul_one]
  rw [← volume_rate cp c,e.deriv_eq,deriv_const]

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
