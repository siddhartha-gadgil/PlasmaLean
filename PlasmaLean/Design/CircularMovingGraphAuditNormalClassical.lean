/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalWeak

/-! # Physical representatives up to all four sides of the displaced interfaces -/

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

theorem Base.classical (base : Base i o U V K F G H) (lift : Deformation i o K L D) :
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
            (∀ q, ⟪R (movedPoint Φ o q),movedNormal Φ o q⟫ = 0)) := by
  have ev := base.weak lift
  obtain ⟨a,b,d⟩ := base.responses lift
  have axis := base.axis
  obtain ⟨dom,oi,oo,nest,inside,cf,cg,ch,vf,vg,vh,fi,gi,go,ho⟩ := base
  obtain ⟨cp,sub,c,fix,shift,tr₁,tr₂⟩ := lift
  obtain ⟨u,_,_,eu,_⟩ := a
  obtain ⟨v,_,_,ev',_⟩ := b
  obtain ⟨w,_,_,ew,_⟩ := d
  filter_upwards [ev,graph_diffeo D cp fix (c.of_le (by norm_num)),graph_orientation D cp (c.of_le (by norm_num)) fix,eu,ev',ew]
    with x ex mv ox ux vx wx
  obtain ⟨Ψ,e,_,_⟩ := mv
  have eq : ⇑Ψ = fun y => y + D x y := funext e
  have h : RegularMove Ψ := by
    constructor
    · rw [eq]
      exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
    · rw [eq]
      exact fun y => (ox y).1
    · rw [eq]
      exact fun y => (ox y).2
  have fx (y) (hy : y ∉ interior K) : Ψ y = y := by
    rw [e,fix x y (fun m => hy (sub m)),add_zero]
  have hu := (ux.1 (u x)).mpr rfl
  have hv := (vx.1 (v x)).mpr rfl
  have hw := (wx.1 (w x)).mpr rfl
  have weak : WeakStack Ψ i o K F G H (u x) (v x) (w x) := ex Ψ e _ _ _ hu hv hw
  refine ⟨Ψ,e,h,u x,v x,w x,hu,hv,hw,weak,?_⟩
  have outer : closure (Ψ '' core o.R o.z) ⊆ interior K := by
    rw [← Ψ.image_closure]
    rintro _ ⟨y,hy,rfl⟩
    by_contra m
    have same : Ψ y = y := Ψ.injective (fx _ m)
    apply m
    rw [same]
    exact inside hy
  have co : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact dom.co.image Ψ.continuous
  have joint := cp.union co
  obtain ⟨δ,pδ,sk⟩ := joint.exists_cthickening_subset_open isOpen_interior (union_subset sub outer)
  let S := cthickening δ (L ∪ closure (Ψ '' core o.R o.z))
  have cs : IsCompact S := joint.cthickening
  have both : L ∪ closure (Ψ '' core o.R o.z) ⊆ interior S :=
    (self_subset_thickening pδ _).trans (interior_maximal
      (thickening_subset_cthickening _ _) isOpen_thickening)
  have inc : closure (Ψ '' core o.R o.z) ⊆ interior S := subset_union_right.trans both
  have si : range (movedPoint Ψ i) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    have m : i.toTestFace.map q ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr (mem_range_self _)
    exact inc (subset_closure (mem_image_of_mem Ψ (nest m)))
  have so : range (movedPoint Ψ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Ψ (.inr (mem_range_self q))
  obtain ⟨ε,pε,hε⟩ := cs.exists_cthickening_subset_open isOpen_interior sk
  have clos : closure (thickening ε S) ⊆ cthickening ε S :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  obtain ⟨r₁,r₂,r₃⟩ := h.recover_sides i o dom oi oo nest inside fx cf.regular cg.regular ch.regular weak cs isOpen_thickening
    (self_subset_thickening pε S) (cs.cthickening.of_isClosed_subset isClosed_closure clos)
    (clos.trans hε)

  obtain ⟨c₁,c₂,c₃⟩ := weak.interior_curl oi oo
  obtain ⟨P,hp⟩ := physical_region r₁ sk weak.1 c₁
  obtain ⟨Q,hq⟩ := physical_region r₂ sk weak.2.1 c₂
  obtain ⟨R,hr⟩ := physical_region r₃ sk weak.2.2.1 c₃
  have ti := h.tangent_core i oi axis dom.ci isOpen_interior si hp.regular hp.flux hp.vacuum
  obtain ⟨tu,tv⟩ := h.tangent_shell i o oi oo dom.ci dom.co axis nest isOpen_interior
    si so hq.regular hq.flux hq.vacuum
  have to' := h.tangent_exterior o oo (nest (subset_closure axis)) dom.co isOpen_interior
    so hr.regular hr.flux hr.vacuum
  exact ⟨S,P,Q,R,cs,subset_union_left.trans both,inc,sk,hp,hq,hr,ti,tu,tv,to'⟩


end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
