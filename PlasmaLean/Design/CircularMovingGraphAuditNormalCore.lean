/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalMean

/-! # Strong convergence of the core field outside the moving collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

theorem Deformation.unchanged (lift : Deformation i o K L D) {x : SurfacePair}
    {Φ : Space ≃ₜ Space} (eq : ∀ y, Φ y = y + D x y) {y : Space} (off : y ∉ L) :
    Φ y = y ∧ ∀ Z, transported Φ Z y = Z y := by
  have h : (Φ : Space → Space) =ᶠ[𝓝 y] id := by
    filter_upwards [lift.compact.isClosed.isOpen_compl.mem_nhds off] with z hz
    rw [eq,lift.fix x z hz,add_zero,id_eq]
  have same : Φ y = y := h.eq_of_nhds
  refine ⟨same,fun Z => ?_⟩
  have fixed : Φ.symm y = y := Φ.symm_apply_eq.mpr same.symm
  rw [transported,fixed,h.fderiv_eq,fderiv_id,ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.adjoint_id]
  rfl

theorem Base.core_limit (base : Base i o U V K F G H) (lift : Deformation i o K L D)
    {S : Set Space} (cp : IsCompact S) (ss : S ⊆ core i.R i.z \ L)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ (Φ : Space ≃ₜ Space), (∀ y, Φ y = y + D x y) →
      ∀ a, WeakCorrection D (core i.R i.z) F x a →
      ∀ (T : Set Space) (P : Space → Space), closure (Φ '' core o.R o.z) ⊆ interior T →
        PhysicalRegion (Φ '' core i.R i.z) T (transported Φ (F + a.val)) P →
        ∀ y ∈ S, ‖P y - F y‖ < ε ∧ ‖fderiv ℝ P y - fderiv ℝ F y‖ < ε := by
  let Ω := core i.R i.z \ L
  have op : IsOpen Ω := base.dom.oi.sdiff lift.compact.isClosed
  have sub : Ω ⊆ core i.R i.z := sdiff_subset
  have k : Ω ⊆ interior K := sub.trans (base.dom.nested.trans (subset_closure.trans base.inside))
  obtain ⟨W,_,wi,reg⟩ := base.cf.regular.localRegular
  have vf : VacuumField Ω F := ⟨op,reg.mono ((subset_inter (sub.trans subset_closure) k).trans wi),
    fun y hy => (base.vf y ⟨sub hy,k hy⟩).2,fun y hy => (base.vf y ⟨sub hy,k hy⟩).1⟩
  obtain ⟨d,pd,run⟩ := small_harmonic vf sub cp ss pe
  obtain ⟨u,cu,zu,ev,_⟩ := (base.responses lift).1
  have sm : ∀ᶠ x in 𝓝 (0 : SurfacePair), ‖u x‖ ^ 2 < d :=
    (cu.continuousAt.norm.pow 2).eventually (gt_mem_nhds (by simpa [zu] using pd))
  filter_upwards [ev,sm] with x hx sx
  intro Φ eq a ha T P inc hp
  have c : Ω ⊆ Φ '' core i.R i.z :=
    fun y hy => ⟨y,sub hy,(lift.unchanged eq hy.2).1⟩
  have t : Ω ⊆ interior T :=
    c.trans ((image_mono base.dom.nested).trans (subset_closure.trans inc))
  have vp := hp.vacuum.mono op (subset_inter (interior_maximal c op) t)
  refine run P vp a (by rwa [(hx.1 a).mp ha]) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset c hp.agrees,
    ae_restrict_mem op.measurableSet] with y hy hΩ
  exact (hy (interior_subset (t hΩ))).trans ((lift.unchanged eq hΩ.2).2 _)

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
