/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTracePhysical

/-! # The four physical traces at order eighteen -/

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


private theorem flux_disjoint (i : CurvedFace) {Z : Space → Space}
    (s : tsupport Z ⊆ (range i.toTestFace.map)ᶜ) :
    (∫ q, flux i Z q ∂cellMeasure) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with q
  simp [SmoothBoundary.flux,image_eq_zero_of_notMem_tsupport
    (show i.toTestFace.map q ∉ tsupport Z from fun m => s m (mem_range_self q))]

theorem stack_face_rules (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    FaceRule i (core i.R i.z) ∧ FaceRule i (core o.R o.z \ core i.R i.z) ∧
      FaceRule o (core o.R o.z \ core i.R i.z) ∧ FaceRule o (core o.R o.z)ᶜ := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have cl (j : CurvedFace) : IsClosed (range j.toTestFace.map) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have op (j : CurvedFace) : IsOpen (core j.R j.z) := (cl j).isOpen_compl.pathComponentIn _
  have m := (op o).measurableSet.diff (op i).measurableSet
  have reg : core o.R o.z \ core i.R i.z ⊆ closure (interior (core o.R o.z \ core i.R i.z)) := by
    rw [shell_closed i o oi nest]
    exact fun _ a => ⟨subset_closure a.1,a.2⟩
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have a : p ∈ closure (core i.R i.z) := by rw [i.closure_core_eq oi]; exact .inr hp
    exact pathComponentIn_subset (nest a)
  refine ⟨⟨(op i).measurableSet,by rw [(op i).interior_eq]; exact subset_closure,
      univ,-1,isOpen_univ,subset_univ _,by norm_num,?_⟩,
    ⟨m,reg,_,1,(cl o).isOpen_compl,fun _ p => disjoint_left.mp sep p,one_ne_zero,?_⟩,
    ⟨m,reg,_, -1,(cl i).isOpen_compl,fun _ p => disjoint_left.mp sep.symm p,by norm_num,?_⟩,
    ⟨(op o).measurableSet.compl,(exterior_closed o oo).ge,univ,1,isOpen_univ,subset_univ _,
      one_ne_zero,?_⟩⟩
  · intro Z c _ _
    rw [core_gauss i oi axis ci c,neg_one_mul]
  · intro Z c _ s
    rw [shell_gauss i o oi oo ci co axis nest c,flux_disjoint o s,sub_zero,one_mul]
  · intro Z c _ s
    rw [shell_gauss i o oi oo ci co axis nest c,flux_disjoint i s,zero_sub,neg_one_mul]
  · intro Z c k _
    rw [exterior_gauss o oo (nest (subset_closure axis)) co c k,one_mul]

def SharpPhysical (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B P : Space → Space) :=
  ∀ e : Plane, ∃ x : ScalarModes, synthesis 18 x = correctionTrace Ψ i B P e

theorem RegularMove.sharp_physical (h : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) (inside : closure (core o.R o.z) ⊆ interior K)
    (cover : closure (Ψ '' core o.R o.z) ⊆ interior S)
    {F G H Q R : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    {a : gradientSpace (core i.R i.z)} {b : gradientSpace (core o.R o.z \ core i.R i.z)}
    {c : gradientSpace (core o.R o.z)ᶜ}
    (ra : RealizedCoordinates i a) (rb : RealizedCoordinates i b) (rc : RealizedCoordinates o b)
    (rd : RealizedCoordinates o c)
    (p : PhysicalRegion (Ψ '' core i.R i.z) S (transported Ψ (F + a.val)) P)
    (q : PhysicalRegion (Ψ '' (core o.R o.z \ core i.R i.z)) S (transported Ψ (G + b.val)) Q)
    (r : PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (H + c.val)) R) :
    SharpPhysical Ψ i F P ∧ SharpPhysical Ψ i G Q ∧ SharpPhysical Ψ o G Q ∧ SharpPhysical Ψ o H R := by
  obtain ⟨ga,gb,gc,gd⟩ := stack_face_rules i o oi oo ci co nest
  have u : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have v : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have vi := (u.trans nest).trans subset_closure
  have off (j : CurvedFace) : range j.toTestFace.map ⊆ (core j.R j.z)ᶜ :=
    fun _ m y => pathComponentIn_subset y m
  rw [← Ψ.image_closure] at cover
  have face (j : CurvedFace) (s : range j.toTestFace.map ⊆ closure (core o.R o.z)) :
      range (movedPoint Ψ j) ⊆ interior S := by
    rintro _ ⟨y,rfl⟩
    exact cover (mem_image_of_mem _ (s (mem_range_self y)))
  exact ⟨ra.physical ga h p (face i vi) cf.regular.localRegular
      (subset_inter u (vi.trans inside)) (fun _ m => (vf _ m).1),
    rb.physical gb h q (face i vi) cg.regular.localRegular
      (fun _ m => ⟨⟨vi m,off i m⟩,inside (vi m)⟩) (fun _ m => (vg _ m).1),
    rc.physical gc h q (face o v) cg.regular.localRegular
      (fun _ m => ⟨⟨v m,fun x => off o m (nest (subset_closure x))⟩,inside (v m)⟩)
      (fun _ m => (vg _ m).1),
    rd.physical gd h r (face o v) ch.regular.localRegular
      (subset_inter (off o) (v.trans inside)) (fun _ m => (vh _ m).1)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
