/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceGauss

/-! # Physical angular components of the transported correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}



variable {C S : Set Space} {v : gradientSpace U} {P : Space → Space}

theorem RegularMove.physical_pull (h : RegularMove Ψ) (mu : MeasurableSet U)
    (p : PhysicalRegion (Ψ '' U) S (transported Ψ (B + v.val)) P) :
    ∀ᵐ x ∂volume.restrict U, Ψ x ∈ S → covector Ψ P x = B x + v.val x := by
  apply (ae_restrict_iff' mu).mpr
  have a := (ae_restrict_iff' (Ψ.measurableEmbedding.measurableSet_image' mu)).mp p.agrees
  rw [ae_iff] at a ⊢
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (h.backward.differentiable (by norm_num)).differentiableOn a)
  intro x hx
  refine ⟨Ψ x,fun b => hx fun m s => ?_,Ψ.symm_apply_apply x⟩
  rw [covector,b (mem_image_of_mem _ m) s,transported,Ψ.symm_apply_apply,Pi.add_apply]
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    (h.invert x).inverse_apply_self]

private theorem covector_sub_curl (h : RegularMove Ψ) (cp : ContDiff ℝ 2 P)
    (cw : ContDiff ℝ 2 W) (x : Space) (p : fieldCurl P (Ψ x) = 0) (w : fieldCurl W x = 0) :
    fieldCurl (covector Ψ P - W) x = 0 := by
  have cv := covector_smooth (n := 1) (h.smooth.of_le (by norm_num))
    (cp.of_le (by norm_num) : ContDiff ℝ 1 P)
  have e := curl_covector (h.smooth.of_le (by norm_num)) (cp.of_le (by norm_num)) x (h.invert x)
  rw [p,map_zero,smul_zero] at e
  have d (A : Space → Space) : fieldCurl A x = curlCLM (fderiv ℝ A x) := by
    rw [fieldCurl,Forms.curlOp_eq_curl]
    rfl
  rw [d,fderiv_sub (cv.differentiable one_ne_zero _) (cw.differentiable (by norm_num) _),
    map_sub,← d,← d,e,w,sub_zero]

/-- A physical coordinate on the moving face, with the reference trace removed. -/
def correctionTrace (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B P : Space → Space)
    (e : Plane) (q : Plane) :=
  ⟪P (movedPoint Ψ i q),fderiv ℝ (movedPoint Ψ i) q e⟫ - tangentValue i e B q

theorem RealizedCoordinates.physical (r : RealizedCoordinates i v)
    (g : FaceRule i U) (h : RegularMove Ψ)
    (p : PhysicalRegion (Ψ '' U) S (transported Ψ (B + v.val)) P)
    (sub : range (movedPoint Ψ i) ⊆ interior S)
    (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0) (e : Plane) :
    ∃ x : ScalarModes, synthesis 18 x = correctionTrace Ψ i B P e := by
  obtain ⟨O,op,s,c⟩ := reg
  obtain ⟨Y,cy,_,m⟩ := cut_regular i.emb.periodicTorus.isCompact_range_torusMap
    op (inc.trans s) le_rfl c
  let D := interior {x | Y x = B x} ∩ interior K ∩ Ψ ⁻¹' interior S
  have od : IsOpen D := (isOpen_interior.inter isOpen_interior).inter
    (isOpen_interior.preimage Ψ.continuous)
  have sd : range i.toTestFace.map ⊆ D := by
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨mem_interior_iff_mem_nhds.mpr (m _ (mem_range_self q)),
      (inc (mem_range_self q)).2⟩,sub (mem_range_self q)⟩
  have cv := covector_smooth (n := 1) (h.smooth.of_le (by norm_num))
    (p.regular.of_le (by norm_num) : ContDiff ℝ 1 P)
  have eq : ∀ᵐ x ∂volume.restrict U, x ∈ D → v.val x = (covector Ψ P - Y) x := by
    filter_upwards [h.physical_pull g.1 p] with x hx d
    rw [Pi.sub_apply,hx (interior_subset d.2),show Y x = B x from interior_subset d.1.1,
      add_sub_cancel_left]
  have z (x) (b : x ∈ interior U ∩ D) : fieldCurl (covector Ψ P - Y) x = 0 := by
    apply covector_sub_curl h p.regular cy
    · apply p.vacuum.curl_eq_zero
      rw [← Ψ.image_interior]
      exact ⟨mem_image_of_mem _ b.1,b.2.2⟩
    have a : Y =ᶠ[𝓝 x] B := mem_interior_iff_mem_nhds.mp b.2.1.1
    rw [fieldCurl,a.fderiv_eq]
    exact curl x ⟨interior_subset b.1,b.2.1.2⟩
  obtain ⟨x,hx⟩ := r.classical g od sd (cv.sub (cy.of_le (by norm_num))) eq z e
  refine ⟨x,hx.trans ?_⟩
  funext q
  have a : fderiv ℝ (movedPoint Ψ i) q =
      (fderiv ℝ Ψ (i.toTestFace.map q)).comp (fderiv ℝ i.toTestFace.map q) :=
    fderiv_comp q (h.smooth.differentiable (by norm_num) _)
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)
  rw [tangentValue,inner_sub_left,covector,ContinuousLinearMap.adjoint_inner_left,
    show Y (i.toTestFace.map q) = _ from (m _ (mem_range_self q)).self_of_nhds,correctionTrace,a]
  rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
