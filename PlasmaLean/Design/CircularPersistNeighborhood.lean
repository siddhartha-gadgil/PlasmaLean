/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistGlue

/-! # Uniform open neighborhoods for families of local estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem neighborhood {α : Type*} {l : Filter α} {P : α → Plane → Prop} {K : Set Plane}
    (cp : IsCompact K) (ev : ∀ a ∈ K, ∀ᶠ z in l ×ˢ 𝓝 a, P z.1 z.2) :
    ∃ S : Set Plane, IsOpen S ∧ K ⊆ S ∧ ∀ᶠ i in l, ∀ a ∈ S, P i a := by
  apply cp.induction_on (p := fun A => ∃ S : Set Plane, IsOpen S ∧ A ⊆ S ∧
    ∀ᶠ i in l, ∀ a ∈ S, P i a)
  · exact ⟨∅,isOpen_empty,Subset.rfl,Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro A B sub ⟨S,o,s,h⟩
    exact ⟨S,o,sub.trans s,h⟩
  · rintro A B ⟨S,o,s,h⟩ ⟨T,u,t,k⟩
    refine ⟨S ∪ T,o.union u,union_subset_union s t,?_⟩
    filter_upwards [h,k] with i hi ki a ha
    exact ha.elim (hi a) (ki a)
  · intro a ha
    obtain ⟨p,hp,q,hq,pq⟩ := eventually_prod_iff.mp (ev a ha)
    obtain ⟨S,s,o,m⟩ := _root_.mem_nhds_iff.mp hq
    exact ⟨S,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),S,o,Subset.rfl,
      hp.mono fun _ h _ k => pq h (s k)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
