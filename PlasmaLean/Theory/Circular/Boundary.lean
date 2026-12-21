/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-! # Nesting compact neighborhoods with disjoint connected frontiers -/

public section
namespace PlasmaLean.Circular
open Set
open scoped Topology

private theorem sides {X : Type*} [TopologicalSpace X] {S T : Set X}
    (ps : IsPreconnected S) (ct : IsClosed T) (h : Disjoint S (frontier T)) :
    S ⊆ interior T ∨ S ⊆ Tᶜ := by
  apply ps.subset_or_subset isOpen_interior ct.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases ht : x ∈ T
  · left
    by_contra hn
    exact disjoint_left.mp h hx ⟨subset_closure ht, hn⟩
  · exact Or.inr ht

private theorem boundary_or_subset {X : Type*} [TopologicalSpace X] {K L : Set X} {x : X}
    (ck : IsClosed K) (cl : IsClosed L) (pl : IsPreconnected L)
    (fk : IsPreconnected (frontier K)) (nk : x ∈ K) (nl : x ∈ L)
    (dis : Disjoint (frontier K) (frontier L)) :
    frontier K ⊆ interior L ∨ L ⊆ interior K := by
  rcases sides fk cl dis with h|h
  · exact Or.inl h
  · have hd : Disjoint L (frontier K) := disjoint_left.mpr fun _ hl hk => h hk hl
    exact Or.inr ((sides pl ck hd).resolve_right fun e => e nl nk)

/-- Two compact connected neighborhoods with connected frontiers cannot
cross without their frontiers meeting. Otherwise each frontier would lie
inside the opposite set, making their union both open and closed. -/
theorem nested_of_disjoint {K L : Set (ℝ × ℝ)}
    (ck : IsCompact K) (cl : IsCompact L) (pk : IsPreconnected K) (pl : IsPreconnected L)
    (fk : IsPreconnected (frontier K)) (fl : IsPreconnected (frontier L))
    (nk : K ∈ 𝓝 0) (nl : L ∈ 𝓝 0) (dis : Disjoint (frontier K) (frontier L)) :
    K ⊆ interior L ∨ L ⊆ interior K := by
  have xk := mem_of_mem_nhds nk
  have xl := mem_of_mem_nhds nl
  rcases boundary_or_subset ck.isClosed cl.isClosed pl fk xk xl dis with hk|h
  · rcases boundary_or_subset cl.isClosed ck.isClosed pk fl xl xk dis.symm with hl|h
    · have eq : K ∪ L = interior K ∪ interior L := by
        refine Subset.antisymm ?_ (union_subset_union interior_subset interior_subset)
        rintro x (hx|hx)
        · exact or_iff_not_imp_left.mpr fun hn => hk ⟨subset_closure hx,hn⟩
        · exact or_iff_not_imp_right.mpr fun hn => hl ⟨subset_closure hx,hn⟩
      have hopen : IsOpen (K ∪ L) := eq.symm ▸ isOpen_interior.union isOpen_interior
      have hu : IsClopen (K ∪ L) := ⟨(ck.union cl).isClosed,hopen⟩
      exact False.elim ((ck.union cl).ne_univ (hu.eq_univ ⟨0,Or.inl xk⟩))
    · exact Or.inl h
  · exact Or.inr h

end PlasmaLean.Circular
