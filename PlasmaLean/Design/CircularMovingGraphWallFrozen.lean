/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMovedFrozenSides
public import PlasmaLean.Design.CircularMovingGraphWallSmall
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Closed-test work of the frozen field across moving interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

variable {Ψ : Space ≃ₜ Space} {V B A : Space → Space} {g h : Label}

/-- Work on a moved interface with a prescribed normal displacement.
The sign is positive for the region on the core side of the interface. -/
def wallPair (Ψ : Space ≃ₜ Space) (i : CurvedFace) (g : Label) (B A : Space → Space) : ℝ :=
  ∫ q, g q * ⟪faceJac (movedPoint Ψ i) q • B (movedPoint Ψ i q),
    A (movedPoint Ψ i q)⟫ ∂cellMeasure

private theorem work_pair (r : RegularMove Ψ)
    {D : Set Space} (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B) (ca : ClosedTest (closure D) A) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧ tsupport Y ⊆ tsupport V ∧
      (∫ x in D, ⟪frozen V B x,A x⟫) = (∫ x in D, fieldDiv Y x) ∧
      ∀ (i : CurvedFace) (f : Label), (∀ q, movedPoint Ψ i q ∈ closure D) →
      (∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      (∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q) →
      movedFlux Ψ i Y = -wallPair Ψ i f B A := by
  obtain ⟨U,op,sub,s,curl⟩ := ca
  obtain ⟨Z,cz,kz,e⟩ := cut_regular cp op sub (by norm_num) s
  let Y := fun x => cross (cross (V x) (B x)) (Z x)
  have c : ContDiff ℝ 1 (fun x => cross (V x) (B x)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  refine ⟨Y,(crossBilinear.contDiff.comp c).clm_apply cz,?_,?_,?_,?_⟩
  · apply kz.mono
    intro x hx z
    exact hx (by simp [Y,show Z x = 0 from z,cross,crossProduct])
  · apply closure_mono
    intro x hx z
    exact hx (by simp [Y,show V x = 0 from z,cross,crossProduct])
  · apply setIntegral_congr_fun md
    intro x hx
    have eq := e x (subset_closure hx)
    have z : fieldCurl Z x = 0 := by
      rw [fieldCurl,eq.fderiv_eq]
      exact curl x (sub (subset_closure hx))
    unfold Y
    rw [curl_div_pair c cz,z,inner_zero_left,sub_zero,eq.self_of_nhds]
    rfl
  intro i f inc tan proj
  have triple (a b w n : Space) :
      ⟪cross (cross a b) w,n⟫ = ⟪b,n⟫ * ⟪w,a⟫ - ⟪a,n⟫ * ⟪w,b⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [movedFlux,wallPair,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [r.flux_eq]
  unfold Y
  rw [triple,tan,proj,(e _ (inc q)).self_of_nhds,real_inner_smul_left,
      r.face_area,real_inner_comm _ (B _)]
  ring


private theorem op_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

private theorem core_face (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    i.toTestFace.map q ∈ closure (core i.R i.z) := by
  rw [i.closure_core_eq oi]
  exact Or.inr (mem_range_self q)

/-- Arbitrary slip at the boundary, arbitrary locally closed test. -/
theorem RegularMove.closed_core (r : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (tan : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (ca : ClosedTest (closure (Ψ '' core i.R i.z)) A) :
    (∫ x in Ψ '' core i.R i.z, ⟪frozen V B x,A x⟫) = wallPair Ψ i g B A := by
  have cp : IsCompact (closure (Ψ '' core i.R i.z)) := by
    rw [← Ψ.image_closure]
    exact ci.image Ψ.continuous
  have inc (q) : movedPoint Ψ i q ∈ closure (Ψ '' core i.R i.z) := by
    rw [← Ψ.image_closure]
    exact mem_image_of_mem _ (core_face i oi q)
  obtain ⟨Y,c,_,_,eq,w⟩ := work_pair r cp (Ψ.isOpenMap _ (op_core i)).measurableSet cv cb ca
  rw [eq,r.gauss i oi axis ci c,w i g inc tan proj,neg_neg]

/-- Both normal traces enter the shell work with opposite orientations. -/
theorem RegularMove.closed_shell (r : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (ti : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (to' : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (pi : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (po : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q)
    (ca : ClosedTest (closure (Ψ '' (core o.R o.z \ core i.R i.z))) A) :
    (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪frozen V B x,A x⟫) =
      wallPair Ψ o h B A - wallPair Ψ i g B A := by
  let D := Ψ '' (core o.R o.z \ core i.R i.z)
  have md : MeasurableSet D := by
    unfold D
    rw [image_sdiff Ψ.injective]
    exact (Ψ.isOpenMap _ (op_core o)).measurableSet.diff (Ψ.isOpenMap _ (op_core i)).measurableSet
  have cp : IsCompact (closure D) := by
    unfold D
    rw [← Ψ.image_closure]
    exact (co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)).image Ψ.continuous
  have sub : Ψ '' (closure (core o.R o.z) \ core i.R i.z) ⊆ closure D := by
    unfold D
    rw [← Ψ.image_closure,← shell_closed i o oi nest]
    exact image_mono (closure_mono interior_subset)
  have ii (q) : movedPoint Ψ i q ∈ closure D := sub (mem_image_of_mem _
    ⟨subset_closure (nest (core_face i oi q)),disjoint_left.mp i.core_off.symm (mem_range_self q)⟩)
  have io (q) : movedPoint Ψ o q ∈ closure D := sub (mem_image_of_mem _
    ⟨core_face o oo q,fun m => disjoint_left.mp o.core_off.symm (mem_range_self q)
      (nest (subset_closure m))⟩)
  obtain ⟨Y,c,_,_,eq,w⟩ := work_pair r cp md cv cb ca
  have ga : (∫ x in D, fieldDiv Y x) = movedFlux Ψ i Y - movedFlux Ψ o Y := by
    unfold D
    rw [r.div_change ((op_core o).measurableSet.diff (op_core i).measurableSet) c]
    exact shell_gauss i o oi oo ci co axis nest
      (flux_divergence (r.smooth.of_le (by norm_num)) r.invert c).1
  change (∫ x in D, ⟪frozen V B x,A x⟫) = _
  rw [eq,ga,w i g ii ti pi,w o h io to' po]
  ring


/-- The support condition removes the wall term. No restriction on tangential
slip is made at the plasma boundary. -/
theorem RegularMove.closed_exterior (r : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z)))
    {W : Set Space} (ow : IsOpen W) (cw : IsCompact (closure W))
    (sw : Ψ '' closure (core o.R o.z) ⊆ W) (supp : tsupport V ⊆ W)
    (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (tan : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q)
    (ca : ClosedTest (closure (W \ Ψ '' core o.R o.z)) A) :
    (∫ x in W \ Ψ '' core o.R o.z, ⟪frozen V B x,A x⟫) = -wallPair Ψ o h B A := by
  let D := W \ Ψ '' core o.R o.z
  have mo := (Ψ.isOpenMap _ (op_core o)).measurableSet
  have md : MeasurableSet D := ow.measurableSet.diff mo
  have cp : IsCompact (closure D) := cw.of_isClosed_subset isClosed_closure
    (closure_mono sdiff_subset)
  have inc (q) : movedPoint Ψ o q ∈ closure D := by
    apply subset_closure
    refine ⟨sw (mem_image_of_mem _ (core_face o oo q)),?_⟩
    rintro ⟨y,hy,ey⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self q) ((show y = o.toTestFace.map q from Ψ.injective ey) ▸ hy)
  obtain ⟨Y,c,k,s,eq,w⟩ := work_pair r cp md cv cb ca
  have loc : (∫ x in D, fieldDiv Y x) = ∫ x in Ψ '' (core o.R o.z)ᶜ, fieldDiv Y x := by
    rw [image_compl_eq Ψ.bijective,← integral_indicator md,← integral_indicator mo.compl]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ (Ψ '' core o.R o.z)ᶜ from hx.2)]
    rw [indicator_of_notMem hx]
    by_cases hu : x ∈ (Ψ '' core o.R o.z)ᶜ
    · rw [indicator_of_mem hu]
      have z : x ∉ tsupport Y := fun m => hx ⟨supp (s m),hu⟩
      rw [fieldDiv,(notMem_tsupport_iff_eventuallyEq.mp z).fderiv_eq]
      simp [divOp]
    rw [indicator_of_notMem hu]
  have ga : (∫ x in Ψ '' (core o.R o.z)ᶜ, fieldDiv Y x) = movedFlux Ψ o Y := by
    rw [r.div_change (op_core o).measurableSet.compl c]
    exact exterior_gauss o oo axis co
      (flux_divergence (r.smooth.of_le (by norm_num)) r.invert c).1 (fluxPull_compact Ψ k)
  change (∫ x in D, ⟪frozen V B x,A x⟫) = _
  rw [eq,loc,ga,w o h inc tan proj]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
