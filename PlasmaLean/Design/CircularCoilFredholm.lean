/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-! # Choosing the shape subspace for the current correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {L : X →L[ℝ] Y}

theorem finite_quotient (fred : L.IsFredholm) : FiniteDimensional ℝ (Y ⧸ L.range) := by
  let _ := fred.finite_coker
  infer_instance

/-- Removing the kernel preserves the full space of accessible linearized errors. -/
theorem exists_complement (fred : L.IsFredholm) :
    ∃ M : Submodule ℝ X, IsClosed (M : Set X) ∧ Function.Injective (L.comp M.subtypeL) ∧
      (L.comp M.subtypeL).range = L.range := by
  obtain ⟨M,hm⟩ := fred.closedComplemented_ker.exists_isTopCompl
  refine ⟨M,hm.symm.isClosed,?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (Submodule.disjoint_def.mp hm.isCompl.disjoint) _
      (show (x : X) - y ∈ L.ker from by
        change L ((x : X) - y) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr e) (M.sub_mem x.property y.property)
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      have m : x ∈ L.ker ⊔ M := by rw [hm.isCompl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp m
      refine ⟨⟨b,hb⟩,?_⟩
      change L b = L (a+b)
      rw [map_add,show L a = 0 from ha,zero_add]

end PlasmaLean.Circular.CoilControl
