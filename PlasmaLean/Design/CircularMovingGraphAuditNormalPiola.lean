/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodBalance
public import PlasmaLean.Design.CircularMovingGraphLocalBalance

/-! # Flux divergence and distributional balance through a change of variables -/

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
open Stress Fields.QSRank
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable {Φ : Space ≃ₜ Space} {Ω : Set Space} {μ : ℝ}

theorem flux_on (h : RegularMove Φ) (op : IsOpen Ω) (c : ContDiffOn ℝ 1 F Ω) :
    ContDiffOn ℝ 1 (fluxPull Φ F) (Φ ⁻¹' Ω) ∧
      ∀ x ∈ Φ ⁻¹' Ω, fieldDiv (fluxPull Φ F) x = (fderiv ℝ Φ x).det * fieldDiv F (Φ x) := by
  suffices ∀ x ∈ Φ ⁻¹' Ω, ContDiffAt ℝ 1 (fluxPull Φ F) x ∧
      fieldDiv (fluxPull Φ F) x = (fderiv ℝ Φ x).det * fieldDiv F (Φ x) from
    ⟨fun x hx => (this x hx).1.contDiffWithinAt,fun x hx => (this x hx).2⟩
  intro x hx
  obtain ⟨A,ca,_,eq⟩ := cut_regular (isCompact_singleton (x := Φ x)) op
    (singleton_subset_iff.mpr hx) (by norm_num) c
  have e := eq (Φ x) rfl
  have f : fluxPull Φ A =ᶠ[𝓝 x] fluxPull Φ F := by
    filter_upwards [Φ.continuous.continuousAt.eventually e] with y hy
    rw [fluxPull,fluxPull,hy]
  obtain ⟨reg,div⟩ := flux_divergence (h.smooth.of_le (by norm_num)) h.invert ca
  refine ⟨reg.contDiffAt.congr_of_eventuallyEq f.symm,?_⟩
  unfold fieldDiv
  rw [← f.fderiv_eq,← e.fderiv_eq]
  exact div x

theorem solenoidal (h : RegularMove Φ) (s : WeakSolenoidal (Φ ⁻¹' Ω) (fluxPull Φ F)) :
    WeakSolenoidal Ω F := by
  intro ψ test cp sub
  have supp : tsupport (ψ ∘ Φ) ⊆ Φ ⁻¹' Ω := by
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono sub
  obtain ⟨a,b⟩ := s _ (test.comp (h.smooth.of_le (by norm_num))) (cp.comp_homeomorph Φ) supp
  have d (x) (_ : x ∈ (univ : Set Space)) : HasFDerivWithinAt Φ (fderiv ℝ Φ x) univ x :=
    (h.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  let Z := fun x => fderiv ℝ ψ x (F x)
  have e : (fun x => |(fderiv ℝ Φ x).det| • Z (Φ x)) =
      fun x => fderiv ℝ (ψ ∘ Φ) x (fluxPull Φ F x) := by
    funext x
    rw [abs_of_pos (h.positive x),fluxPull,fderiv_comp x (test.differentiable one_ne_zero _)
      (h.smooth.differentiable (by norm_num) x),ContinuousLinearMap.comp_apply,map_smul,
      (h.invert x).self_apply_inverse,map_smul]
  have int := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ d
    Φ.injective.injOn Z).mpr (by rw [e]; exact a.integrableOn)
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ d
    Φ.injective.injOn Z
  rw [image_univ,Φ.surjective.range_eq,integrableOn_univ] at int
  rw [image_univ,Φ.surjective.range_eq,e,setIntegral_univ,setIntegral_univ] at eq
  exact ⟨int,eq.trans b⟩

theorem pull_jump (h : RegularMove Φ) (i : CurvedFace) (r : Plane)
    (e : ∃ v, fderiv ℝ (movedPoint Φ i) r v = F (movedPoint Φ i r) - G (movedPoint Φ i r)) :
    ∃ v, fderiv ℝ i.toTestFace.map r v =
      fluxPull Φ F (i.toTestFace.map r) - fluxPull Φ G (i.toTestFace.map r) := by
  obtain ⟨v,hv⟩ := e
  change fderiv ℝ (⇑Φ ∘ i.toTestFace.map) r v =
    F (Φ (i.toTestFace.map r)) - G (Φ (i.toTestFace.map r)) at hv
  rw [fderiv_comp r (h.smooth.differentiable (by norm_num) _)
    (show DifferentiableAt ℝ i.toTestFace.map r from (i.ak _ trivial).differentiableAt),
    ContinuousLinearMap.comp_apply] at hv
  refine ⟨(fderiv ℝ Φ (i.toTestFace.map r)).det • v,?_⟩
  rw [map_smul,fluxPull,fluxPull,← smul_sub,← map_sub,← hv,(h.invert _).inverse_apply_self]

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
