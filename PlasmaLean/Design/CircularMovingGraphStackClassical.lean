/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorCurl
public import PlasmaLean.Design.CircularMovingGraphRecoveredSides

/-! # Pointwise vacuum fields tangent to the two displaced faces -/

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

theorem graph_stack_classical (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ShiftEnergy i o s D L ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y) ∧
      CollarH1 D (core i.R i.z) F i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G o ∧
      CollarH1 D (core o.R o.z)ᶜ H o ∧
      CollarH2 D (core i.R i.z) F i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G o 4 ∧
      CollarH2 D (core o.R o.z)ᶜ H o 4 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        RegularMove Φ ∧
        (∃ a b c, WeakCorrection D (core i.R i.z) F x a ∧
          WeakCorrection D (core o.R o.z \ core i.R i.z) G x b ∧
          WeakCorrection D (core o.R o.z)ᶜ H x c ∧
          WeakStack Φ i o K F G H a b c ∧
          ∃ (S : Set Space) (P Q R : Space → Space),
            IsCompact S ∧ L ⊆ interior S ∧ closure (Φ '' core o.R o.z) ⊆ interior S ∧ S ⊆ interior K ∧
            PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P ∧
            PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) Q ∧
            PhysicalRegion (Φ '' (core o.R o.z)ᶜ) S (transported Φ (H + c.val)) R ∧
            (∀ q, ⟪P (movedPoint Φ i q),movedNormal Φ i q⟫ = 0) ∧
            (∀ q, ⟪Q (movedPoint Φ i q),movedNormal Φ i q⟫ = 0) ∧
            (∀ q, ⟪Q (movedPoint Φ o q),movedNormal Φ o q⟫ = 0) ∧
            (∀ q, ⟪R (movedPoint Φ o q),movedNormal Φ o q⟫ = 0)) ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_recovery i o hs pi po dom oi oo nest inside cf cg ch vf vg vh fi gi go ho
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,?_⟩
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  filter_upwards [ev] with x ex
  obtain ⟨Φ,e,h,⟨u,v,w,hu,hv,hw,weak,recov⟩,geom⟩ := ex
  have outer := geom.2.2.2.2.2.2
  have co : IsCompact (closure (Φ '' core o.R o.z)) := by
    rw [← Φ.image_closure]
    exact dom.co.image Φ.continuous
  have joint := cp.union co
  obtain ⟨δ,pδ,sk⟩ := joint.exists_cthickening_subset_open isOpen_interior (union_subset sub outer)
  let S := cthickening δ (L ∪ closure (Φ '' core o.R o.z))
  have cs : IsCompact S := joint.cthickening
  have both : L ∪ closure (Φ '' core o.R o.z) ⊆ interior S :=
    (self_subset_thickening pδ _).trans (interior_maximal
      (thickening_subset_cthickening _ _) isOpen_thickening)
  have inc : closure (Φ '' core o.R o.z) ⊆ interior S := subset_union_right.trans both
  have si : range (movedPoint Φ i) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    have m : i.toTestFace.map q ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr (mem_range_self _)
    exact inc (subset_closure (mem_image_of_mem Φ (nest m)))
  have so : range (movedPoint Φ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Φ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Φ (.inr (mem_range_self q))
  obtain ⟨r₁,r₂,r₃⟩ := recov S cs sk
  obtain ⟨c₁,c₂,c₃⟩ := weak.interior_curl oi oo
  obtain ⟨P,hp⟩ := physical_region r₁ sk weak.1 c₁
  obtain ⟨Q,hq⟩ := physical_region r₂ sk weak.2.1 c₂
  obtain ⟨R,hr⟩ := physical_region r₃ sk weak.2.2.1 c₃
  have ti := h.tangent_core i oi axis dom.ci isOpen_interior si hp.regular hp.flux hp.vacuum
  obtain ⟨tu,tv⟩ := h.tangent_shell i o oi oo dom.ci dom.co axis nest isOpen_interior
    si so hq.regular hq.flux hq.vacuum
  have to' := h.tangent_exterior o oo (nest (subset_closure axis)) dom.co isOpen_interior
    so hr.regular hr.flux hr.vacuum
  exact ⟨Φ,e,h,⟨u,v,w,hu,hv,hw,weak,S,P,Q,R,cs,subset_union_left.trans both,inc,sk,hp,hq,hr,ti,tu,tv,to'⟩,geom⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
