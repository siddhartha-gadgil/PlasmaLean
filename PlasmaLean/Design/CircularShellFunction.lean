/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoreCharts

/-! # The signed defining function of a nested shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Boundary

open Set Fields

structure Cell (B : Space → Space) (U S : Set Space) (r : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 r
  pos : ∀ x, 0 < r x ↔ x ∈ U
  zero : ∀ x, r x = 0 ↔ x ∈ S
  reg : ∀ x ∈ S, fderiv ℝ r x ≠ 0
  field : ∀ x ∈ S, B x ≠ 0 ∧ fderiv ℝ r x (B x) = 0

variable {B : Space → Space} {U S V T : Set Space} {r s : Space → ℝ}

theorem Cell.closed_side (i : Cell B U S r) (x : Space) : 0 ≤ r x ↔ x ∈ U ∪ S := by
  rw [mem_union,← i.pos,← i.zero,le_iff_lt_or_eq,eq_comm (a := (0:ℝ))]

/-- The two traces of the product differential are nonzero multiples
of the original conormals, with opposite orientations. -/
theorem Cell.shell (i : Cell B U S r) (o : Cell B V T s) (inc : U ∪ S ⊆ V) :
    Cell B (V \ (U ∪ S)) (S ∪ T) (fun x => -r x * s x) := by
  have nested (x) (h : 0 ≤ r x) := (o.pos x).mpr (inc ((i.closed_side x).mp h))
  have inner (x) (h : x ∈ S) :
      0 < s x ∧ fderiv ℝ (fun y => -r y * s y) x = s x • (-fderiv ℝ r x) := by
    have e := (i.zero x).mpr h
    refine ⟨nested x e.ge,?_⟩
    have d := (((i.smooth.differentiable (by norm_num)) x).hasFDerivAt.neg.mul
      ((o.smooth.differentiable (by norm_num)) x).hasFDerivAt).fderiv
    simp only [Pi.neg_apply,e,neg_zero,zero_smul,zero_add] at d
    exact d
  have outer (x) (h : x ∈ T) :
      r x < 0 ∧ fderiv ℝ (fun y => -r y * s y) x = (-r x) • fderiv ℝ s x := by
    have e := (o.zero x).mpr h
    refine ⟨lt_of_not_ge (fun hx => (nested x hx).ne e.symm),?_⟩
    have d := (((i.smooth.differentiable (by norm_num)) x).hasFDerivAt.neg.mul
      ((o.smooth.differentiable (by norm_num)) x).hasFDerivAt).fderiv
    simp only [Pi.neg_apply,e,zero_smul,add_zero] at d
    exact d
  refine ⟨i.smooth.neg.mul o.smooth,?_,?_,?_,?_⟩
  · intro x
    rw [mem_sdiff,← o.pos,← i.closed_side,not_le,mul_pos_iff,neg_pos,neg_neg_iff_pos]
    exact ⟨fun h => h.elim And.symm
      (fun h => False.elim ((nested x h.1.le).not_gt h.2)),fun h => Or.inl h.symm⟩
  · intro x
    rw [mem_union,← i.zero,← o.zero,mul_eq_zero,neg_eq_zero]
  · rintro x (h | h)
    · rw [(inner x h).2]
      exact smul_ne_zero (inner x h).1.ne' (neg_ne_zero.mpr (i.reg x h))
    · rw [(outer x h).2]
      exact smul_ne_zero (neg_ne_zero.mpr (outer x h).1.ne) (o.reg x h)
  · rintro x (h | h)
    · refine ⟨(i.field x h).1,?_⟩
      rw [(inner x h).2]
      simp [(i.field x h).2]
    · refine ⟨(o.field x h).1,?_⟩
      rw [(outer x h).2]
      simp [(o.field x h).2]

end PlasmaLean.Circular.Boundary
