/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphDiffeo
public import PlasmaLean.Design.CircularMovingGraphEmbedding
public import PlasmaLean.Design.CircularMovingGraphExtension
public import PlasmaLean.Design.CircularMovingMaterialEquilibrium

/-! # Simultaneous ambient motion of the two meridional graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
variable (i o : CurvedFace) {s : ℕ}

theorem pair_extension (hs : 6 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ Disjoint A L ∧ ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.chart (synthesis s x.2) q) := by
  have ci : IsClosed (range i.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have co : IsClosed (range o.toTestFace.map) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨F,L,cL,dL,f,fl,fi⟩ := i.graph_extension hs pi (ca.union co)
    (disjoint_union_left.mpr ⟨ai,sep.symm⟩)
  obtain ⟨G,M,cM,dM,g,gm,go⟩ := o.graph_extension hs po (ca.union ci)
    (disjoint_union_left.mpr ⟨ao,sep⟩)
  let D : SurfacePair →ₗ[ℝ] (Space → Space) :=
    F.comp (LinearMap.fst _ _ _) + G.comp (LinearMap.snd _ _ _)
  refine ⟨D,L ∪ M,cL.union cM,disjoint_union_right.mpr
    ⟨(disjoint_union_left.mp dL).1,(disjoint_union_left.mp dM).1⟩,?_,?_,?_⟩
  · exact (f.comp ((contDiff_fst.fst).prodMk contDiff_snd)).add
      (g.comp ((contDiff_fst.snd).prodMk contDiff_snd))
  · intro x y hy
    change F x.1 y + G x.2 y = _
    rw [fl _ _ (fun h => hy (.inl h)),gm _ _ (fun h => hy (.inr h)),add_zero]
  · intro x q
    have a := (disjoint_left.mp dL) (.inr (mem_range_self q))
    have b := (disjoint_left.mp dM) (.inr (mem_range_self q))
    simp [D,fl _ _ a,gm _ _ b,fi,go,chart,velocity]

def movedR (s : ℕ) (x : ScalarModes) (a u : ℝ) :=
  i.R a u + synthesis s x (a,u) * i.meridionalR (a,u)

def movedZ (s : ℕ) (x : ScalarModes) (a u : ℝ) :=
  i.z a u + synthesis s x (a,u) * i.meridionalZ (a,u)

private theorem graph_core (Φ : Space ≃ₜ Space) (base : Φ (circle 0) = circle 0)
    {R z : ℝ → ℝ → ℝ}
    (face : ∀ q, Φ (i.toTestFace.map q) = Forms.torusMap R z q) :
    Φ '' core i.R i.z = core R z ∧
    Φ '' range i.toTestFace.map = range (Forms.torusMap R z) := by
  have surf : Φ '' range i.toTestFace.map = range (Forms.torusMap R z) := by
    rw [← range_comp,show Φ ∘ i.toTestFace.map = Forms.torusMap R z from funext face]
  refine ⟨?_,surf⟩
  have eq : Φ '' (range i.toTestFace.map)ᶜ = (range (Forms.torusMap R z))ᶜ := by
    rw [image_compl_eq Φ.bijective,surf]
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change JoinedIn (range i.toTestFace.map)ᶜ (circle 0) y at hy
    have h := hy.map Φ.continuous.continuousOn
    rw [eq,base] at h
    exact h
  · intro y hy
    refine ⟨Φ.symm y,?_,Φ.apply_symm_apply y⟩
    change JoinedIn (range (Forms.torusMap R z))ᶜ (circle 0) y at hy
    have h := hy.map Φ.symm.continuous.continuousOn
    rw [← eq,image_image,Φ.symm_apply_eq.mpr base.symm] at h
    simp at h
    exact h

/-- Both interfaces arise from one deformation, with support away from the
reference point and outside the protected region. -/
theorem graph_domains (hs : 6 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      (∀ x q, (i.toTestFace.map q + D x (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (o.toTestFace.map q + D x (o.toTestFace.map q) = o.chart (synthesis s x.2) q)) ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR s x.1) (i.movedZ s x.1) ∧
        Φ '' core o.R o.z = core (o.movedR s x.2) (o.movedZ s x.2) ∧
        Stress.StackDomains (i.movedR s x.1) (i.movedZ s x.1)
          (o.movedR s x.2) (o.movedZ s x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have si : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]
    exact subset_union_right
  have so : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  let A := (interior K)ᶜ ∪ {circle 0}
  have ai : Disjoint A (range i.toTestFace.map) := by
    apply disjoint_left.mpr
    rintro y (h|rfl) hy
    · exact h (inside (subset_closure (nest (si hy))))
    · exact pathComponentIn_subset axis hy
  have ao : Disjoint A (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    rintro y (h|rfl) hy
    · exact h (inside (so hy))
    · exact pathComponentIn_subset (dom.nested axis) hy
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (nest (si h))
  obtain ⟨D,L,cp,dis,c,fix,fg⟩ := i.pair_extension o hs pi po
    (isOpen_interior.isClosed_compl.union isClosed_singleton) ai ao sep
  have sub : L ⊆ interior K := fun _ h =>
    Classical.byContradiction fun n => disjoint_left.mp dis (.inl n) h
  have base : circle 0 ∉ L := disjoint_left.mp dis (.inr rfl)
  refine ⟨D,L,cp,sub,base,c,fix,fg,?_⟩
  filter_upwards [graph_diffeo D cp fix c,
    (continuous_fst.tendsto (0 : SurfacePair)).eventually (i.graph_embedding pi hs),
    (continuous_snd.tendsto (0 : SurfacePair)).eventually (o.graph_embedding po hs)]
    with x h ei eo
  obtain ⟨Φ,ev,sf,sb⟩ := h
  have point : Φ (circle 0) = circle 0 := by rw [ev,fix _ _ base,add_zero]
  have fi (q) : Φ (i.toTestFace.map q) = i.chart (synthesis s x.1) q :=
    (ev _).trans (fg x q).1
  have fo (q) : Φ (o.toTestFace.map q) = o.chart (synthesis s x.2) q :=
    (ev _).trans (fg x q).2
  refine ⟨Φ,ev,sf,sb,fi,fo,?_⟩
  simp only [i.chart_eq pi] at fi
  simp only [o.chart_eq po] at fo
  obtain ⟨ci,ri⟩ := i.graph_core Φ point fi
  obtain ⟨co,ro⟩ := o.graph_core Φ point fo
  have stays : closure (Φ '' core o.R o.z) ⊆ interior K := by
    rw [← Φ.image_closure]
    rintro _ ⟨y,hy,rfl⟩
    by_contra n
    have eq : Φ (Φ y) = Φ y := by rw [ev (Φ y),fix _ _ (mt (@sub _) n),add_zero]
    exact n ((Φ.injective eq).symm ▸ inside hy)
  refine ⟨ci,co,?_,by rw [← Φ.image_closure]; exact image_mono nest,stays⟩
  refine ⟨ei,eo,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold movedR movedZ
  · rw [← ci]; exact Φ.isOpenMap _ dom.oi
  · rw [← co]; exact Φ.isOpenMap _ dom.oo
  · rw [← ci,← Φ.image_closure]; exact dom.ci.image Φ.continuous
  · rw [← co,← Φ.image_closure]; exact dom.co.image Φ.continuous
  · rw [← ci,← co]; exact image_mono dom.nested
  · rw [← ci,← Φ.image_closure]; exact image_mono dom.first
  · rw [← ci,← co,← Φ.image_closure,← image_sdiff Φ.injective]
    exact image_mono dom.middle
  · rw [← ri]
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨mem_image_of_mem _ (dom.inside hy).1,mem_image_of_mem _ (dom.inside hy).2⟩
  · rw [← ro]
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨mem_image_of_mem _ (dom.outside hy).1,interior_subset (stays ?_)⟩
    rw [← Φ.image_closure]
    exact mem_image_of_mem _ (so hy)


end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
