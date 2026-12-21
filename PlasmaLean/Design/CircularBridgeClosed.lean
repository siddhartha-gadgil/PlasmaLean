/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPeriod

/-! # Closed winding sets and the adjacent retained endpoints -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Set

theorem retained_closed (γ : ℝ) (n : ℕ) : IsClosed (retained γ n) := by
  unfold retained
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun k =>
    isClosed_le continuous_const (by fun_prop)

theorem bracket {S : Set ℝ} (cl : IsClosed S) {a b x : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ Icc a b) :
    ∃ l ∈ S ∩ Icc a b, ∃ r ∈ S ∩ Icc a b, x ∈ Icc l r ∧
      (∀ y ∈ S, y ≤ x → y ≤ l) ∧ (∀ y ∈ S, x ≤ y → r ≤ y) := by
  have left : (S ∩ Iic x).Nonempty := ⟨a,ha,hx.1⟩
  have right : (S ∩ Ici x).Nonempty := ⟨b,hb,hx.2⟩
  have lb : BddAbove (S ∩ Iic x) := ⟨x,fun _ h => h.2⟩
  have rb : BddBelow (S ∩ Ici x) := ⟨x,fun _ h => h.2⟩
  have hl := (cl.inter isClosed_Iic).csSup_mem left lb
  have hr := (cl.inter isClosed_Ici).csInf_mem right rb
  exact ⟨_,⟨hl.1,le_csSup lb ⟨ha,hx.1⟩,le_trans hl.2 hx.2⟩,
    _,⟨hr.1,le_trans hx.1 hr.2,csInf_le rb ⟨hb,hx.2⟩⟩,⟨hl.2,hr.2⟩,
    fun _ hy h => le_csSup lb ⟨hy,h⟩,fun _ hy h => csInf_le rb ⟨hy,h⟩⟩

end PlasmaLean.Circular.CoilControl
