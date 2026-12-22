/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDomainComparison

/-! # Pasting a compact chart homeomorphism to the identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist




private theorem paste_map {T : Set BoxPoint} (ct : IsCompact T) {F G : BoxPoint → Space}
    (cf : Continuous F) (cg : Continuous G)
    (same : ∀ p ∈ T, ∀ q ∈ T, F p = F q → G p = G q)
    (bd : ∀ p ∈ T, F p ∉ interior (F '' T) → G p = F p) :
    ∃ f : Space → Space, Continuous f ∧ (∀ p ∈ T, f (F p) = G p) ∧
      ∀ x ∉ F '' T, f x = x := by
  classical
  let f : Space → Space := fun x => if h : x ∈ F '' T then G h.choose else x
  have eq (p) (hp : p ∈ T) : f (F p) = G p := by
    have h : F p ∈ F '' T := mem_image_of_mem F hp
    rw [show f (F p) = G h.choose from dite_eq_left h]
    exact same _ h.choose_spec.1 p hp h.choose_spec.2
  have off (x) (hx : x ∉ F '' T) : f x = x := dite_eq_right hx
  have fix (x) (hx : x ∉ interior (F '' T)) : f x = x := by
    by_cases h : x ∈ F '' T
    · obtain ⟨p,hp,rfl⟩ := h
      exact (eq p hp).trans (bd p hp hx)
    · exact off x h
  refine ⟨f,continuous_iff_isClosed.mpr ?_,eq,off⟩
  intro s cs
  have pre : f ⁻¹' s = F '' (T ∩ G ⁻¹' s) ∪ ((interior (F '' T))ᶜ ∩ s) := by
    ext x
    change f x ∈ s ↔ _
    constructor
    · intro hx
      by_cases hi : x ∈ interior (F '' T)
      · obtain ⟨p,hp,rfl⟩ := interior_subset hi
        exact Or.inl ⟨p,⟨hp,by rwa [mem_preimage,← eq p hp]⟩,rfl⟩
      · exact Or.inr ⟨hi,(fix x hi) ▸ hx⟩
    · rintro (⟨p,⟨hp,hs⟩,rfl⟩ | ⟨hi,hs⟩)
      · rwa [eq p hp]
      · rwa [fix x hi]
  rw [pre]
  exact ((ct.inter_right (cs.preimage cg)).image cf).isClosed.union
    (isOpen_interior.isClosed_compl.inter cs)

theorem paste_homeo {T : Set BoxPoint} (ct : IsCompact T) {F G : BoxPoint → Space}
    (cf : Continuous F) (cg : Continuous G)
    (same : ∀ p ∈ T, ∀ q ∈ T, F p = F q ↔ G p = G q)
    (onto : F '' T = G '' T) (bd : ∀ p ∈ T, F p ∉ interior (F '' T) → G p = F p) :
    ∃ e : Space ≃ₜ Space, (∀ p ∈ T, e (F p) = G p) ∧ ∀ x ∉ F '' T, e x = x := by
  obtain ⟨f,cf',fe,fo⟩ := paste_map ct cf cg (fun p hp q hq => (same p hp q hq).mp) bd
  have rev (p) (hp : p ∈ T) (h : G p ∉ interior (G '' T)) : F p = G p := by
    rw [← onto] at h
    obtain ⟨q,hq,eq⟩ := (show G p ∈ F '' T by rw [onto]; exact mem_image_of_mem G hp)
    have e := bd q hq (eq.symm ▸ h)
    exact ((same p hp q hq).mpr (e.trans eq).symm).trans eq
  obtain ⟨g,cg',ge,go⟩ := paste_map ct cg cf (fun p hp q hq => (same p hp q hq).mpr) rev
  have l : Function.LeftInverse g f := by
    intro x
    by_cases h : x ∈ F '' T
    · obtain ⟨p,hp,rfl⟩ := h
      rw [fe p hp,ge p hp]
    · rw [fo x h,go x (by rwa [← onto])]
  have r : Function.RightInverse g f := by
    intro x
    by_cases h : x ∈ G '' T
    · obtain ⟨p,hp,rfl⟩ := h
      rw [ge p hp,fe p hp]
    · rw [go x h,fo x (by rwa [onto])]
  exact ⟨⟨⟨f,g,l,r⟩,cf',cg'⟩,fe,fo⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
