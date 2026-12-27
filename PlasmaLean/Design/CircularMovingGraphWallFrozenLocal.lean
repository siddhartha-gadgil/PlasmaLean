/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFrozen

/-! # Closed-test work for locally regular magnetic fields -/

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

private theorem cut_frozen {D Ω : Set Space} (cp : IsCompact (closure D)) (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω) (V : Space → Space) :
    ∃ Z : Space → Space, ContDiff ℝ 1 Z ∧ EqOn Z B (closure D) ∧ frozen V Z =ᵐ[volume.restrict D] frozen V B := by
  obtain ⟨Z,c,_,e⟩ := cut_regular cp op sub (by norm_num) cb
  refine ⟨Z,c,fun x hx => (e x hx).self_of_nhds,?_⟩
  apply ae_restrict_of_ae_restrict_of_subset (subset_closure : D ⊆ closure D)
  apply ae_restrict_of_forall_mem isClosed_closure.measurableSet
  intro x hx
  have eq : (fun y => cross (V y) (Z y)) =ᶠ[𝓝 x] (fun y => cross (V y) (B y)) := by
    filter_upwards [e x hx] with y hy
    rw [hy]
  rw [frozen,frozen,fieldCurl,fieldCurl,eq.fderiv_eq]

theorem frozen_local_mem {D Ω : Set Space} (cp : IsCompact (closure D)) (op : IsOpen Ω)
    (sub : closure D ⊆ Ω) (cv : ContDiff ℝ 1 V) (cb : ContDiffOn ℝ 1 B Ω) :
    MemLp (frozen V B) 2 (volume.restrict D) := by
  obtain ⟨Z,cz,_,eq⟩ := cut_frozen cp op sub cb V
  apply MemLp.ae_eq eq
  have c : Continuous (frozen V Z) := by
    have ca : ContDiff ℝ 1 (fun y => cross (V y) (Z y)) :=
      (crossBilinear.contDiff.comp cv).clm_apply cz
    have da := ca.continuous_fderiv one_ne_zero
    unfold frozen fieldCurl curlOp
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact ((c.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set subset_closure

private theorem cut_pair {D : Set Space} {Z : Space → Space} {i : CurvedFace}
    (inc : ∀ q, movedPoint Ψ i q ∈ closure D) (e : EqOn Z B (closure D)) :
    wallPair Ψ i g Z A = wallPair Ψ i g B A := by
  apply integral_congr_ae
  filter_upwards with q
  rw [e (inc q)]

private theorem cut_work {D : Set Space} {Z : Space → Space}
    (e : frozen V Z =ᵐ[volume.restrict D] frozen V B) :
    (∫ x in D, ⟪frozen V Z x,A x⟫) = (∫ x in D, ⟪frozen V B x,A x⟫) := by
  apply integral_congr_ae
  filter_upwards [e] with x hx
  rw [hx]

private theorem op_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

private theorem core_face (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    i.toTestFace.map q ∈ closure (core i.R i.z) := by
  rw [i.closure_core_eq oi]
  exact Or.inr (mem_range_self q)

/-- Arbitrary slip at the boundary, arbitrary locally closed test. -/
theorem RegularMove.closed_core_local (r : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (cv : ContDiff ℝ 1 V)
    {Ω : Set Space} (op : IsOpen Ω) (subΩ : closure (Ψ '' core i.R i.z) ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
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
  obtain ⟨Z,cz,e,eq⟩ := cut_frozen cp op subΩ cb V
  have t (q) : ⟪Z (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by rw [e (inc q),tan]
  rw [← cut_work eq,r.closed_core i oi axis ci cv cz t proj ca,cut_pair inc e]

/-- Both normal traces enter the shell work with opposite orientations. -/
theorem RegularMove.closed_shell_local (r : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cv : ContDiff ℝ 1 V)
    {Ω : Set Space} (op : IsOpen Ω) (subΩ : closure (Ψ '' (core o.R o.z \ core i.R i.z)) ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (ti : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (to' : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (pi : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (po : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q)
    (ca : ClosedTest (closure (Ψ '' (core o.R o.z \ core i.R i.z))) A) :
    (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪frozen V B x,A x⟫) =
      wallPair Ψ o h B A - wallPair Ψ i g B A := by
  let D := Ψ '' (core o.R o.z \ core i.R i.z)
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
  obtain ⟨Z,cz,e,eq⟩ := cut_frozen cp op subΩ cb V
  have t (q) : ⟪Z (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by rw [e (ii q),ti]
  have u (q) : ⟪Z (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0 := by rw [e (io q),to']
  rw [← cut_work eq,r.closed_shell i o oi oo axis ci co nest cv cz t u pi po ca,
    cut_pair ii e,cut_pair io e]

/-- The support condition removes the wall term. No restriction on tangential
slip is made at the plasma boundary. -/
theorem RegularMove.closed_exterior_local (r : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z)))
    {W : Set Space} (ow : IsOpen W) (cw : IsCompact (closure W))
    (sw : Ψ '' closure (core o.R o.z) ⊆ W) (supp : tsupport V ⊆ W)
    (cv : ContDiff ℝ 1 V)
    {Ω : Set Space} (op : IsOpen Ω) (subΩ : closure (W \ Ψ '' core o.R o.z) ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (tan : ∀ q, ⟪B (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ o q),movedNormal Ψ o q⟫ = h q)
    (ca : ClosedTest (closure (W \ Ψ '' core o.R o.z)) A) :
    (∫ x in W \ Ψ '' core o.R o.z, ⟪frozen V B x,A x⟫) = -wallPair Ψ o h B A := by
  let D := W \ Ψ '' core o.R o.z
  have cp : IsCompact (closure D) := cw.of_isClosed_subset isClosed_closure
    (closure_mono sdiff_subset)
  have inc (q) : movedPoint Ψ o q ∈ closure D := by
    apply subset_closure
    refine ⟨sw (mem_image_of_mem _ (core_face o oo q)),?_⟩
    rintro ⟨y,hy,ey⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self q) ((show y = o.toTestFace.map q from Ψ.injective ey) ▸ hy)
  obtain ⟨Z,cz,e,eq⟩ := cut_frozen cp op subΩ cb V
  have t (q) : ⟪Z (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0 := by rw [e (inc q),tan]
  rw [← cut_work eq,r.closed_exterior o oo axis co ow cw sw supp cv cz t proj ca,cut_pair inc e]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
