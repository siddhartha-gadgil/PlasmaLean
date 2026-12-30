/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodWeak
public import PlasmaLean.Design.CircularMovingGraphNearTraces

/-! # Pulling a physical correction back to the energy completion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit

theorem move_ae {U : Set Space} (m : MeasurableSet U) {Ψ : Space ≃ₜ Space}
    (r : RegularMove Ψ) {p : Space → Prop}
    (a : ∀ᵐ y ∂volume.restrict (Ψ '' U), p y) :
    ∀ᵐ x ∂volume.restrict U, p (Ψ x) := by
  apply (ae_restrict_iff' m).mpr
  have b := (ae_restrict_iff' (Ψ.measurableEmbedding.measurableSet_image' m)).mp a
  rw [ae_iff] at b ⊢
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (r.backward.differentiable (by norm_num)).differentiableOn b)
  intro x hx
  exact ⟨Ψ x,fun w => hx (fun a => w (mem_image_of_mem Ψ a)),Ψ.symm_apply_apply x⟩

theorem pull {U S : Set Space} (m : MeasurableSet U) {Ψ : Space ≃ₜ Space}
    (r : RegularMove Ψ) {B P : Space → Space}
    (h : PhysicalRegion (Ψ '' U) S (transported Ψ B) P) :
    ∀ᵐ x ∂volume.restrict U, Ψ x ∈ S → covector Ψ P x = B x := by
  filter_upwards [move_ae m r h.agrees] with x hx h
  apply ext_inner_right ℝ
  intro z
  rw [covector,hx h,transported,Ψ.symm_apply_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,(r.invert x).inverse_apply_eq.mpr rfl]

theorem pull_period {i : CurvedFace} {U S : Set Space} (o : Approach i U)
    [IsFiniteMeasure (volume.restrict U)] (m : MeasurableSet U) {Ψ : Space ≃ₜ Space}
    (r : RegularMove Ψ) {B P : Space → Space} (u : gradientSpace U)
    (h : PhysicalRegion (Ψ '' U) S (transported Ψ (B + u.val)) P)
    (p : range (movedPoint Ψ i) ⊆ interior S) {V : Set Space}
    (ov : IsOpen V) (iv : range i.toTestFace.map ⊆ V) (c : ContDiffOn ℝ 1 B V) :
    ∀ ψ, Stress.meridional (movedPoint Ψ i) P ψ = Stress.meridional i.toTestFace.map B ψ := by
  obtain ⟨G,cg,g⟩ := ExteriorDecay.extend i.emb.periodicTorus.isCompact_range_torusMap.isClosed ov iv c
  let A := interior {x | G x = B x} ∩ Ψ ⁻¹' interior S
  have oa : IsOpen A := isOpen_interior.inter (isOpen_interior.preimage Ψ.continuous)
  have ya : range i.toTestFace.map ⊆ A := by
    rintro _ ⟨q,rfl⟩
    exact ⟨mem_interior_iff_mem_nhds.mpr (g _ (mem_range_self q)),p (mem_range_self q)⟩
  have a : Stress.ZeroPeriod i.toTestFace.map (covector Ψ P - G) := by
    refine o.period u ((covector_smooth (n:=1) (r.smooth.of_le (by norm_num))
      (h.regular.of_le (by norm_num))).continuous.sub cg.continuous) ?_ oa ya
    filter_upwards [pull m r h] with x hx h
    have e : G x = B x := interior_subset h.1
    rw [Pi.sub_apply,hx (interior_subset h.2),Pi.add_apply,e,add_sub_cancel_left]
  intro ψ
  have hm : ContDiff ℝ 1 i.toTestFace.map := i.ak.contDiff
  have me : ContDiff ℝ 1 (movedPoint Ψ i) := (r.smooth.of_le (by norm_num)).comp hm
  have j {F : Plane → Space} {Y : Space → Space} (d : ContDiff ℝ 1 F)
      (e : ContinuousOn Y (range F)) :
      IntervalIntegrable (fun t => ⟪Y (F (t,ψ)),fderiv ℝ F (t,ψ) (1,0)⟫) volume 0 (2*π) := by
    have v := continuous_id.prodMk (continuous_const (y:=ψ) (X:=ℝ))
    exact (((e.comp_continuous d.continuous (fun q => mem_range_self q)).comp v).inner
      (((d.continuous_fderiv one_ne_zero).comp v).clm_apply continuous_const)).intervalIntegrable _ _
  apply sub_eq_zero.mp
  specialize a ψ
  unfold Stress.meridional at *
  rw [← intervalIntegral.integral_sub (j me h.regular.continuous.continuousOn)
    (j hm (c.continuousOn.mono iv))]
  refine Eq.trans ?_ a
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Pi.sub_apply,inner_sub_left,(g (i.toTestFace.map (t,ψ)) (mem_range_self (t,ψ))).self_of_nhds,covector,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪P ((Ψ ∘ i.toTestFace.map) (t,ψ)), fderiv ℝ (Ψ ∘ i.toTestFace.map) (t,ψ) (1,0)⟫ - _ = _
  rw [fderiv_comp _ (r.smooth.differentiable (by norm_num) _)
    (hm.differentiable one_ne_zero _)]
  rfl

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
