/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSweepRadius

/-! # Choosing the interior side of a torus collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology PhaseData

theorem side_choice {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (ne : (core R z).Nonempty) (cp : IsCompact (closure (core R z))) {A B : Set Space}
    (pa : IsPathConnected A) (pb : IsPathConnected B)
    (da : Disjoint A (range (torusMap R z))) (db : Disjoint B (range (torusMap R z)))
    (cover : ∀ x ∈ range (torusMap R z), A ∪ B ∪ range (torusMap R z) ∈ 𝓝 x) :
    (A ⊆ core R z ∧ Disjoint B (closure (core R z))) ∨
    (B ⊆ core R z ∧ Disjoint A (closure (core R z))) := by
  let T := range (torusMap R z)
  have ct : IsCompact T := emb.periodicTorus.isCompact_range_torusMap
  have op : IsOpen (core R z) := ct.isClosed.isOpen_compl.pathComponentIn _
  have fin : ¬ IsCompact (univ : Set Space) :=
    fun h => not_compactSpace_iff.mpr (inferInstance : NoncompactSpace Space)
      (isCompact_univ_iff.mp h)
  have bd : closure (core R z) ⊆ core R z ∪ T := by
    intro x hx
    by_cases h : x ∈ core R z
    · exact Or.inl h
    right
    by_contra ht
    have dis : Disjoint {x} T := Set.disjoint_singleton_left.mpr ht
    exact Set.disjoint_left.mp (outside_core ct.isClosed (isPathConnected_singleton x)
      dis (mem_singleton x) h) (mem_singleton x) hx
  have one : A ⊆ core R z ∨ B ⊆ core R z := by
    by_contra! no
    obtain ⟨a,ha,na⟩ := Set.not_subset.mp no.1
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp no.2
    have oa := outside_core ct.isClosed pa da ha na
    have ob := outside_core ct.isClosed pb db hb nb
    have cl : IsClosed (core R z) := by
      apply isClosed_of_closure_subset
      intro x hx
      rcases bd hx with h|h
      · exact h
      obtain ⟨y,hy,cy⟩ := mem_closure_iff_nhds.mp hx _ (cover x h)
      rcases hy with (ya|yb)|yt
      · exact False.elim (Set.disjoint_left.mp oa ya (subset_closure cy))
      · exact False.elim (Set.disjoint_left.mp ob yb (subset_closure cy))
      · exact False.elim (pathComponentIn_subset cy yt)
    have e := (show IsClopen (core R z) from ⟨cl,op⟩).eq_univ ne
    exact fin (by rwa [cl.closure_eq,e] at cp)
  have both (ha : A ⊆ core R z) (hb : B ⊆ core R z) : False := by
    have co : IsCompact (closure (core R z) ∪ T) := cp.union ct
    have o : IsOpen (closure (core R z) ∪ T) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      intro x hx
      have h : x ∈ core R z ∪ T := hx.elim (fun e => bd e) Or.inr
      rcases h with h|h
      · exact mem_of_superset (op.mem_nhds h) (fun _ y => Or.inl (subset_closure y))
      · exact mem_of_superset (cover x h)
          (union_subset_union ((union_subset ha hb).trans subset_closure) Subset.rfl)
    have e := (show IsClopen (closure (core R z) ∪ T) from ⟨co.isClosed,o⟩).eq_univ
      (ne.mono fun _ hx => Or.inl (subset_closure hx))
    exact fin (e ▸ co)
  rcases one with ha|hb
  · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (both ha)
    exact Or.inl ⟨ha,outside_core ct.isClosed pb db hx nx⟩
  · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (fun ha => both ha hb)
    exact Or.inr ⟨hb,outside_core ct.isClosed pa da hx nx⟩

end PlasmaLean.Circular.Construction.Flow.Persist
