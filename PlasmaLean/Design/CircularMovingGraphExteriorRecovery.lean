/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Classical recovery from the exterior weak equations alone -/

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
open AmbientShift
open scoped ContDiff

open Metric

open Fields.QSRank CoilControl.Newtonian Newtonian.Smooth
variable {Ψ : Space ≃ₜ Space} {K L : Set Space}

/-- The exterior weak test identity and zero flux suffice for local classical
recovery, independently of any fields on the other side of the interface. -/
theorem RegularMove.recover_exterior (h : RegularMove Ψ) (o : CurvedFace)
    (oo : o.Outward (core o.R o.z)) (op : IsOpen (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (inside : closure (core o.R o.z) ⊆ interior K)
    (fix : ∀ x, x ∉ interior K → Ψ x = x) (cp : IsCompact L) (sub : L ⊆ interior K)
    {H : Space → Space} (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    {c : gradientSpace (core o.R o.z)ᶜ}
    (nf : NoFlux (Ψ '' (core o.R o.z)ᶜ) (interior K) (transported Ψ (H + c.val)))
    (data : ∃ J : BoundaryCurrent 9 o, ∀ A : Space → Space, ContDiff ℝ 2 A →
      HasCompactSupport A → tsupport A ⊆ interior K →
      (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ (H + c.val) x⟫) =
        fullPair J H (covector Ψ A)) :
    ∃ (S : Set Space) (R : Space → Space), IsCompact S ∧ L ⊆ interior S ∧
      closure (Ψ '' core o.R o.z) ⊆ interior S ∧ S ⊆ interior K ∧
      PhysicalRegion (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (H + c.val)) R ∧
      ∀ q, ⟪R (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0 := by
  obtain ⟨J,tests⟩ := data
  have base : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,go⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have outer : closure (Ψ '' core o.R o.z) ⊆ interior K := by
    rw [← Ψ.image_closure]
    rintro _ ⟨y,hy,rfl⟩
    by_contra n
    exact n (show Ψ y ∈ interior K by rw [Ψ.injective (fix _ n)]; exact inside hy)
  have cm : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact co.image Ψ.continuous
  have joint := cp.union cm
  obtain ⟨δ,pδ,sk⟩ := joint.exists_cthickening_subset_open isOpen_interior (union_subset sub outer)
  let S := cthickening δ (L ∪ closure (Ψ '' core o.R o.z))
  have cs : IsCompact S := joint.cthickening
  have both : L ∪ closure (Ψ '' core o.R o.z) ⊆ interior S :=
    (self_subset_thickening pδ _).trans (interior_maximal
      (thickening_subset_cthickening _ _) isOpen_thickening)
  have inc : closure (Ψ '' core o.R o.z) ⊆ interior S := subset_union_right.trans both
  have so : range (movedPoint Ψ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Ψ (.inr (mem_range_self q))
  obtain ⟨r,pr,hr⟩ := cs.exists_cthickening_subset_open isOpen_interior sk
  have cl : closure (thickening r S) ⊆ cthickening r S :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have mo := op.measurableSet.compl
  have lo := h.window_integrable mo ch.localRegular op.isClosed_compl Subset.rfl fix
    isOpen_thickening (cs.cthickening.of_isClosed_subset isClosed_closure cl) (cl.trans hr) c
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have eo : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  have fo : frontier (Ψ '' (core o.R o.z)ᶜ) ⊆ range (movedPoint Ψ o) := by
    rw [← Ψ.image_frontier,show range (movedPoint Ψ o) = Ψ '' range o.toTestFace.map from
      range_comp Ψ o.toTestFace.map]
    exact image_mono (frontier_exterior oo)
  have recov : Recovered (Ψ '' (core o.R o.z)ᶜ) S (transported Ψ (H + c.val)) := by
    refine recover_vector cs isOpen_thickening (self_subset_thickening pr S)
      (Ψ.measurableEmbedding.measurableSet_image' mo) lo ?_
    intro e
    obtain ⟨u,d,k,_,m⟩ := h.current_match o oo base co J
      (ch.on_face o (subset_inter eo (ro.trans inside))) e isClosed_empty (empty_disjoint _)
    refine ⟨u,d,k,fun x hx => m.flat x (fo hx),?_⟩
    intro φ cφ kφ s
    obtain ⟨⟨a,t,z⟩,eq⟩ := local_split isOpen_thickening lo nf
      (subset_closure.trans (cl.trans hr)) e cφ kφ s
    rw [eq,tests _ a t z,h.green_exterior o oo base co (d.of_le (by norm_num)) k cφ kφ,
      m.pair φ (cφ.of_le (by norm_num))]
  have curl : InteriorCurl (Ψ '' (core o.R o.z)ᶜ) (interior K) (transported Ψ (H + c.val)) := by
    intro A ca ka sa
    rw [tests A ca ka (sa.trans inter_subset_right)]
    have off (q : Plane) : movedPoint Ψ o q ∉ tsupport A := by
      intro m
      have n := (sa m).1
      rw [← Ψ.image_interior,interior_compl,o.closure_core_eq oo] at n
      obtain ⟨y,ny,ey⟩ := n
      exact ny (.inr ⟨q,(Ψ.injective ey).symm⟩)
    have zero (q) : covector Ψ A (o.toTestFace.map q) = 0 := by
      unfold covector
      rw [show A (Ψ (o.toTestFace.map q)) = 0 from image_eq_zero_of_notMem_tsupport (off q),map_zero]
    have z (q) : cross (covector Ψ A (o.toTestFace.map q)) (H (o.toTestFace.map q)) = 0 := by
      change crossBilinear _ _ = 0
      rw [zero,map_zero]
      rfl
    simp only [fullPair,faceCurl,BoundaryCurrent.pair,SmoothBoundary.flux]
    simp_rw [z,zero]
    simp
  obtain ⟨R,reg⟩ := physical_region recov sk nf curl
  exact ⟨S,R,cs,subset_union_left.trans both,inc,sk,reg,
    h.tangent_exterior o oo base co isOpen_interior so reg.regular reg.flux reg.vacuum⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
