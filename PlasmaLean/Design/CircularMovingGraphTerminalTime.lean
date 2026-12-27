/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphModalEnergy

/-! # First contact in a voltage step with absorbing boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

def terminalTime (U : Set Space) (h : ℝ) (p : ℝ → Space) :=
  sInf (insert h (Icc 0 h ∩ p ⁻¹' Uᶜ))

variable {U : Set Space} {h : ℝ} {p : ℝ → Space}

theorem terminal_spec (op : IsOpen U) (ph : 0 ≤ h) (cp : Continuous p)
    (start : p 0 ∈ U) :
    let t := terminalTime U h p
    t ∈ Icc 0 h ∧ (∀ s ∈ Ico 0 t, p s ∈ U) ∧
    ((t = h ∧ ∀ s ∈ Icc 0 h, p s ∈ U) ∨ p t ∈ frontier U) := by
  intro t
  let K := insert h (Icc 0 h ∩ p ⁻¹' Uᶜ)
  have compact : IsCompact K :=
    (isCompact_Icc.inter_right (op.isClosed_compl.preimage cp)).insert h
  have m : IsLeast K t := compact.isLeast_sInf (insert_nonempty _ _)
  have le : t ≤ h := m.2 (mem_insert _ _)
  have pt : 0 ≤ t := by
    rcases m.1 with e|a
    · exact e.symm ▸ ph
    exact a.1.1
  have earlier (s) (hs : s ∈ Ico 0 t) : p s ∈ U := by
    by_contra n
    exact hs.2.not_ge (m.2 (.inr ⟨⟨hs.1,hs.2.le.trans le⟩,n⟩))
  refine ⟨⟨pt,le⟩,earlier,?_⟩
  by_cases inside : p t ∈ U
  · have e : t = h := m.1.resolve_right fun a => a.2 inside
    left
    refine ⟨e,fun s hs => ?_⟩
    rcases (hs.2.trans e.ge).eq_or_lt with r|r
    · exact r.symm ▸ inside
    exact earlier s ⟨hs.1,r⟩
  right
  have nz : 0 ≠ t := fun e => inside (e ▸ start)
  have hcl : t ∈ closure (Ico 0 t) := by rw [closure_Ico nz]; exact right_mem_Icc.mpr pt
  have sub : p '' Ico 0 t ⊆ U := image_subset_iff.mpr (fun s a => earlier s a)
  rw [frontier,op.interior_eq]
  exact ⟨closure_mono sub (image_closure_subset_closure_image cp (mem_image_of_mem p hcl)),inside⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {z : V}
  {m q : ℝ} {x : V → ℝ → Space} {v : ℝ → Space}

theorem Driven.stopped_energy (d : Driven B ψ z m q (x z) v h)
    (s : Differentiable ℝ ψ) (van : ∀ y ∈ frontier U, ψ y = 0)
    (op : IsOpen U) (ph : 0 ≤ h) (cx : Continuous (x z)) (start : x z 0 ∈ U) :
    kinetic m (v (terminalTime U h (x z))) - kinetic m (v 0) =
      ⟪z,q • ψ (x z 0) - q • killedMoment U h ψ x z⟫ := by
  obtain ⟨ht,_,endpt⟩ := terminal_spec op ph cx start
  rw [d.energy s _ ht]
  unfold killedMoment
  rcases endpt with ⟨e,stay⟩|wall
  · rw [e,ite_eq_left stay]
  have exit : ¬ ∀ t ∈ Icc 0 h, x z t ∈ U := fun keep =>
    wall.2 (op.interior_eq.symm ▸ keep _ ht)
  rw [ite_eq_right exit,van _ wall]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
