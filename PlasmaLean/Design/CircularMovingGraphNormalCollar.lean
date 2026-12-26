/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalInverse
public import PlasmaLean.Design.CircularMovingFluxOrientation

/-! # A stable angular frame for a closed neighborhood of the face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff

open CoilControl.SmoothBoundary

variable {i : CurvedFace} {P Q : AmbientShift}

/-- On the face, the infinitesimal generator is the corresponding coordinate vector. -/
theorem Translates.generator_face {e : Plane} (h : P.Translates i e) (q : Plane) :
    P.generator (i.toTestFace.map q) = fderiv ℝ i.toTestFace.map q e := by
  have d : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add q
  have df : DifferentiableAt ℝ i.toTestFace.map (q + (0:ℝ) • e) :=
    (i.ak _ trivial).differentiableAt
  have g := df.hasFDerivAt.comp_hasDerivAt 0 d
  have a := P.generator_rate (i.toTestFace.map q)
  rw [show (fun t => P.move t (i.toTestFace.map q)) =
    i.toTestFace.map ∘ fun t => q + t • e from funext fun t => h t q] at a
  simpa only [zero_smul,add_zero] using a.unique g

/-- The angular area vector does not vanish anywhere on the embedded face. -/
theorem Translates.angularNormal_ne (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    {x : Space} (hx : x ∈ range i.toTestFace.map) : P.angularNormal Q x ≠ 0 := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨σ,hs,ori⟩ := i.flux_orientation
  rw [angularNormal,hp.generator_face,hq.generator_face,ori]
  have p : 0 < i.area q := jac_positive i.toClockFace _
  intro h
  have b := congrArg norm h
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,hs,abs_of_pos p,i.unit,one_mul,mul_one,
    norm_zero] at b
  exact p.ne' b

end AmbientShift
namespace GraphMetric

open AmbientShift Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L Ω : Set Space} {B : Space → Space}
    {i : CurvedFace} {P Q : AmbientShift}

/-- Choose one compact neighborhood on which the frame determinant is positive
simultaneously for all small graph perturbations. -/
theorem frame_near (cp : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1)) :
    ∃ K : Set Space, IsCompact K ∧ range i.toTestFace.map ⊆ interior K ∧
      ∀ᶠ t in 𝓝 (0:X), ∀ x ∈ K, 0 < ⟪P.angularNormal Q x,metric D t x (P.angularNormal Q x)⟫ := by
  obtain ⟨A,c,e⟩ := graph_metric D cp sm fix
  let N := P.angularNormal Q
  have cn : Continuous N :=
    (crossBilinear.continuous.comp P.generator_regular.continuous).clm_apply
      Q.generator_regular.continuous
  let V := {p : X × Space | 0 < ⟪N p.2,A p.1 p.2 (N p.2)⟫}
  have sub : ({0} : Set X) ×ˢ range i.toTestFace.map ⊆ interior V := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,hx⟩
    have cm : ContinuousAt (fun p : X × Space => A p.1 p.2) (0,x) :=
      (c.continuousAt.comp (f := Prod.fst) (x := ((0 : X),x)) continuousAt_fst).eval continuousAt_snd
    have h : ContinuousAt (fun p : X × Space => ⟪N p.2,A p.1 p.2 (N p.2)⟫) (0,x) :=
      (cn.comp continuous_snd).continuousAt.inner
        (cm.clm_apply (cn.comp continuous_snd).continuousAt)
    apply mem_interior_iff_mem_nhds.mpr
    apply h.eventually (lt_mem_nhds ?_)
    change 0 < ⟪N x,A 0 x (N x)⟫
    rw [e.self_of_nhds,metric_zero,ContinuousLinearMap.id_apply]
    exact real_inner_self_pos.mpr (hp.angularNormal_ne hq hx)
  have ck : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨W,Z,ow,oz,ww,zz,inc⟩ := generalized_tube_lemma isCompact_singleton ck isOpen_interior sub
  obtain ⟨δ,pδ,b⟩ := ck.exists_cthickening_subset_open oz zz
  refine ⟨cthickening δ (range i.toTestFace.map),ck.cthickening,
    (self_subset_thickening pδ _).trans (interior_maximal
      (thickening_subset_cthickening _ _) isOpen_thickening),?_⟩
  filter_upwards [ow.mem_nhds (ww (mem_singleton _)),e] with t ht et x hx
  rw [← et]
  exact interior_subset (inc (show (t,x) ∈ W ×ˢ Z from ⟨ht,b hx⟩))

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
