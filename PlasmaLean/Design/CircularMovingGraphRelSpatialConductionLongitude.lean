/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFamily

/-! # A lower bound on longitude circulation from a field-strength floor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Metric Real
open scoped Interval RealInnerProductSpace ContDiff
open Vacuum Stress Forms PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
namespace Conduction

variable {R Z : ℝ → ℝ → ℝ} {H : Space → Space} {U : Set Space}

theorem periodic_critical {f : AnglePoint → ℝ} (cf : Continuous f)
    (px : ∀ q, f (q + (2*π,0)) = f q) (pt : ∀ q, f (q + (0,2*π)) = f q) :
    ∃ q, fderiv ℝ f q = 0 := by
  have cp : IsCompact (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨q,_,mx⟩ := cp.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩ cf.continuousOn
  refine ⟨q,IsLocalMax.fderiv_eq_zero (Eventually.of_forall ?_)⟩
  rintro ⟨x,t⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => f (x,t-k • (2*π))) (2*π) :=
    fun s => by simpa using px (s,t-k • (2*π))
  have et : Function.Periodic (fun t => f (x,t)) (2*π) :=
    fun s => by simpa using pt (x,s)
  have eq : f (x-n • (2*π),t-k • (2*π)) = f (x,t) :=
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
  change f (x,t) ≤ f q
  rw [← eq]
  exact mx (show (x-n • (2*π),t-k • (2*π)) ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π) from
    ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩)

/-- The length of the azimuthal component of a surface velocity is at
most the full Euclidean speed, even when the radius depends on both angles. -/
theorem azimuthal_speed (e : EmbeddedTorus R Z) (q u : AnglePoint) :
    |R q.1 q.2 * u.2| ≤ ‖fderiv ℝ (torusMap R Z) q u‖ := by
  let a := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ)
  let b := (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)
  let r := fun p : AnglePoint => R p.1 p.2
  let X := torusMap R Z
  have dr : DifferentiableAt ℝ r q := e.contDiff_R.differentiable (by norm_num) q
  have dx : DifferentiableAt ℝ X q :=
    e.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) q
  have ds : HasFDerivAt (fun z : AnglePoint => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have ca := DFunLike.congr_fun ((a.hasFDerivAt.comp q dx.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.cos)) u
  have cb := DFunLike.congr_fun ((b.hasFDerivAt.comp q dx.hasFDerivAt).unique
    (dr.hasFDerivAt.mul ds.sin)) u
  let V := fderiv ℝ X q u
  have id : R q.1 q.2 * u.2 = cos q.2 * V 1 - sin q.2 * V 0 := by
    change r q * u.2 = cos q.2 * b V - sin q.2 * a V
    simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul] at ca cb
    unfold V
    rw [ca,cb,show (ContinuousLinearMap.snd ℝ ℝ ℝ) u = u.2 from rfl]
    linear_combination -(r q * u.2) * cos_sq_add_sin_sq q.2
  rw [id]
  change _ ≤ ‖V‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  have z := sq_nonneg (sin q.2 * V 1 + cos q.2 * V 0)
  have h := sq_nonneg (V 2)
  linear_combination z + h + ((V 0)^2+(V 1)^2) * cos_sq_add_sin_sq q.2

/-- It suffices to know the trace primitive up to a longitudinal period.
An extremum of its periodic part detects the full tangent velocity. -/
theorem longitude_at_critical (e : EmbeddedTorus R Z) {B : Space → Space}
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R Z) q v = B (torusMap R Z q))
    {c : ℝ} {f : AnglePoint → ℝ} (cf : Continuous f)
    (px : ∀ q, f (q + (2*π,0)) = f q) (pt : ∀ q, f (q + (0,2*π)) = f q)
    (df : ∀ q u, ⟪B (torusMap R Z q),fderiv ℝ (torusMap R Z) q u⟫ =
      fderiv ℝ f q u + c * u.2) :
    ∃ q : AnglePoint, |R q.1 q.2| * ‖B (torusMap R Z q)‖ ≤ |c| := by
  obtain ⟨q,z⟩ := periodic_critical cf px pt
  obtain ⟨u,du⟩ := tan q
  refine ⟨q,?_⟩
  have val := df q u
  rw [du,real_inner_self_eq_norm_sq,z,zero_apply,zero_add] at val
  have s := azimuthal_speed e q u
  rw [du,abs_mul] at s
  by_cases h : B (torusMap R Z q) = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  rw [mul_assoc,← sq,val,← abs_of_nonneg (show 0 ≤ c * u.2 by rw [← val]; positivity),abs_mul]
  exact (mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left s (abs_nonneg _))


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
