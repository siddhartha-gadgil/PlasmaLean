/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceMaterial

/-! # Angular observation formula for differentiable vector traces -/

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

private theorem sub_curl (h : RegularMove Ψ) (cp : ContDiff ℝ 2 P)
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

theorem FaceRule.physical_coeff
    (g : FaceRule i U) (h : RegularMove Ψ)
    (p : PhysicalRegion (Ψ '' U) S (transported Ψ (B + v.val)) P)
    (sub : range (movedPoint Ψ i) ⊆ interior S)
    (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0) (T : TangentialTrace U (coordinate i e))
    (k : FaceMode) : realLoad (correctionTrace Ψ i B P e) k = T.coeff k v := by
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
    apply sub_curl h p.regular cy
    · apply p.vacuum.curl_eq_zero
      rw [← Ψ.image_interior]
      exact ⟨mem_image_of_mem _ b.1,b.2.2⟩
    have a : Y =ᶠ[𝓝 x] B := mem_interior_iff_mem_nhds.mp b.2.1.1
    rw [fieldCurl,a.fderiv_eq]
    exact curl x ⟨interior_subset b.1,b.2.1.2⟩
  rw [g.coeff od sd (cv.sub (cy.of_le (by norm_num))) eq z T k]
  refine congrArg (fun f => realLoad f k) (Eq.symm ?_)
  funext q
  have a : fderiv ℝ (movedPoint Ψ i) q =
      (fderiv ℝ Ψ (i.toTestFace.map q)).comp (fderiv ℝ i.toTestFace.map q) :=
    fderiv_comp q (h.smooth.differentiable (by norm_num) _)
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)
  rw [tangentValue,inner_sub_left,covector,ContinuousLinearMap.adjoint_inner_left,
    show Y (i.toTestFace.map q) = _ from (m _ (mem_range_self q)).self_of_nhds,correctionTrace,a]
  rfl


private theorem spectral_dot_curve (hs : 4 ≤ (18:ℕ)) {A : ℝ → VectorModes}
    (da : DifferentiableAt ℝ A 0) {F : ScalarModes → VectorModes}
    (cf : ContDiff ℝ 1 F) (x u : ScalarModes) :
    DifferentiableAt ℝ (fun t : ℝ => vectorDot hs (A t) (F (t • x)) - u) 0 := by
  have d : DifferentiableAt ℝ (fun t : ℝ => t • x) 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const x).differentiableAt
  have a : DifferentiableAt ℝ (fun t => vectorDot hs (A t)) 0 :=
    (vectorDot hs).differentiableAt.comp (0:ℝ) da
  exact (a.clm_apply ((cf.differentiable one_ne_zero _).comp (0:ℝ) d)).sub
    (differentiableAt_const u)

theorem spectral_rows (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    {w : ℝ → gradientSpace U} (realized : RealizedCoordinates i (w 0))
    {A : ℝ → VectorModes} (da : DifferentiableAt ℝ A 0)
    {x : ScalarModes} (physical : ∀ᶠ t in 𝓝 (0:ℝ), ∃ (Ψ : Space ≃ₜ Space)
      (P : Space → Space) (S : Set Space), RegularMove Ψ ∧
      PhysicalRegion (Ψ '' U) S (transported Ψ (B + (w t).val)) P ∧
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.chart (synthesis 19 (t • x)) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q))
    (q e : Plane) :
    ∃ (T : TangentialTrace U (coordinate i e))
      (y : ℝ → ScalarModes) (y' : ScalarModes), HasDerivAt y y' 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ k, realLoad (synthesis 18 (y t)) k = T.coeff k (w t)) ∧
        synthesis 18 (y t) q = ⟪vectorEval (s := 18) (by norm_num) q (A t),
          fderiv ℝ (i.toTestFace.map + t • i.velocity (synthesis 19 x)) q e⟫ -
          tangentValue i e B q := by
  have hs : 4 ≤ (18:ℕ) := by norm_num
  obtain ⟨T,_⟩ := realized e
  obtain ⟨F,cf,ef⟩ := i.chart_tangent pos e
  obtain ⟨u,hu⟩ := tangent_spectral i e b
  let y := fun t : ℝ => vectorDot hs (A t) (F (t • x)) - u
  have dy : DifferentiableAt ℝ y 0 := spectral_dot_curve hs da cf x u
  refine ⟨T,y,_,dy.hasDerivAt,?_⟩
  have row (t : ℝ) (p : Plane) :
      synthesis 18 (y t) p = ⟪vectorEval hs p (A t),
        fderiv ℝ (i.chart (synthesis 19 (t • x))) p e⟫ - tangentValue i e B p := by
    have a : evaluate hs p (vectorDot hs (A t) (F (t • x))) =
        ⟪vectorEval hs p (A t),vectorEval hs p (F (t • x))⟫ :=
      (spectralTrace hs).dot_eval p (A t) (F (t • x))
    unfold y
    rw [← evaluate_apply hs,map_sub,a,ef,evaluate_apply,hu]
  filter_upwards [physical] with t ht
  obtain ⟨Ψ,P,S,h,p,s,m,a⟩ := ht
  have eq : synthesis 18 (y t) = correctionTrace Ψ i B P e := by
    funext z
    rw [row,a,correctionTrace,m]
  refine ⟨fun k => ?_,?_⟩
  · rw [eq,g.physical_coeff h p s reg inc curl T]
  · rw [row,i.cell_motion (by norm_num)]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
