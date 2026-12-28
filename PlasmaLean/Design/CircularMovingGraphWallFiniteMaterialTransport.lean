/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialSpatial

/-! # Square integrability and inverse regularity on the moving cell -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

theorem matrix_mem (cp : IsCompact (closure D)) (md : MeasurableSet D)
    {A : Space → Space →L[ℝ] Space} (a : ContinuousOn A (closure D))
    (m : MemLp B 2 (volume.restrict D)) :
    MemLp (fun x => A x (B x)) 2 (volume.restrict D) := by
  have e : AEStronglyMeasurable (fun x => A x (B x)) (volume.restrict D) :=
    (show Continuous (fun z : (Space →L[ℝ] Space) × Space => z.1 z.2) by fun_prop
      ).comp_aestronglyMeasurable (((a.mono subset_closure).aestronglyMeasurable md).prodMk
      m.aestronglyMeasurable)
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn a
  refine m.of_le_mul (c := M) e ?_
  filter_upwards [ae_restrict_mem md] with x hx
  exact (A x).le_of_opNorm_le (b _ (subset_closure hx)) _

theorem bounded_weight (cp : IsCompact (closure D)) (md : MeasurableSet D)
    {f g : Space → ℝ} (c : ContinuousOn f (closure D)) (i : IntegrableOn g D) :
    IntegrableOn (fun x => f x * g x) D := by
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn c
  apply i.bdd_mul ((c.mono subset_closure).aestronglyMeasurable md) (c:=M)
  filter_upwards [ae_restrict_mem md] with x hx using b x (subset_closure hx)

variable (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
include c

theorem smooth_inverse {x : Space} (j : 0 < J R t x) :
    ContDiffAt ℝ 2 (R t).symm (R t x) := by
  obtain ⟨L,e⟩ := invertible j
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have q : HasFDerivAt (R t) (L : Space →L[ℝ] Space) ((R t).symm (R t x)) := by
    rw [e,(R t).symm_apply_apply]
    exact (ct.differentiable (by norm_num) x).hasFDerivAt
  exact (R t).toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _) q ct.contDiffAt

/-- Frozen-in transport preserves square integrability under a smooth,
orientation-preserving deformation, even for a rough reference flux. -/
theorem push_mem (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (j : ∀ x ∈ closure D, 0 < J R t x) (m : MemLp B 2 (volume.restrict D)) :
    MemLp (pushField (R t) B) 2 (volume.restrict ((R t) '' D)) := by
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have d (x : Space) (_ : x ∈ D) :=
    (ct.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have a : Continuous (F R t) := (smooth_F c).continuous.comp
    (continuous_const.prodMk continuous_id)
  have k := matrix_mem cp md a.continuousOn m
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt cp.measure_lt_top⟩
  have i : IntegrableOn (pushField (R t) B) ((R t) '' D) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md d
      (R t).injective.injOn]
    refine IntegrableOn.congr_fun (k.integrable (by norm_num : (1 : ENNReal) ≤ 2)) ?_ md
    intro x hx
    have p : 0 < (fderiv ℝ (R t) x).det := j _ (subset_closure hx)
    simp only [pushField,(R t).symm_apply_apply]
    rw [smul_smul,mul_inv_cancel₀ (abs_pos.mpr p.ne').ne',
      one_smul]
    rfl
  apply (memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mpr
  change IntegrableOn _ ((R t) '' D)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md d
    (R t).injective.injOn]
  have b : Continuous (J R t) := (smooth_J c).continuous.comp
    (continuous_const.prodMk continuous_id)
  have w : ContinuousOn (fun x => (J R t x)⁻¹) (closure D) :=
    b.continuousOn.inv₀ (fun x hx => (j x hx).ne')
  refine (bounded_weight cp md w (square_int k)).congr_fun ?_ md
  intro x hx
  have p : 0 < (fderiv ℝ (R t) x).det := j _ (subset_closure hx)
  simp only [pushField,(R t).symm_apply_apply]
  rw [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos p,
    abs_of_pos (inv_pos.mpr p)]
  unfold J F
  field_simp

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
