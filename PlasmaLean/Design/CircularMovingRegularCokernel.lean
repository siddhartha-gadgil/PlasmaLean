/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceEquilibrium

/-! # Closed range and regularity of weak nullvectors imply index zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

theorem regular_cokernel {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : X →L[ℝ] Y}
    (closed : IsClosed (L.range : Set Y)) (finite : FiniteDimensional ℝ L.ker)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (symm : ∀ x g, B x (L g) = B g (L x)) (inj : Function.Injective B)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (reg : ∀ ℓ : Y →L[ℝ] ℝ, (∀ x, ℓ (L x) = 0) → ∃ g, ∀ y, ℓ y = B g y) :
    FiniteDimensional ℝ (Y ⧸ L.range) ∧
      Module.finrank ℝ L.ker = Module.finrank ℝ (Y ⧸ L.range) := by
  let := finite
  let := closed
  have desc (g : L.ker) : L.range ≤ (B g).ker := by
    rintro _ ⟨x,rfl⟩
    change B g (L x) = 0
    rw [symm,show L g = 0 from g.property,map_zero]
  let A : L.ker →ₗ[ℝ] Module.Dual ℝ (Y ⧸ L.range) :=
    { toFun := fun g => L.range.liftQ (B g) (desc g)
      map_add' := by
        intro g k
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp
      map_smul' := by
        intro a g
        apply LinearMap.ext
        intro y
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp }
  have ai : Function.Injective A := by
    intro g k e
    refine Subtype.ext (inj (LinearMap.ext fun y => ?_))
    exact DFunLike.congr_fun e (Submodule.Quotient.mk y)
  let T : (Y ⧸ L.range) →ₗ[ℝ] Module.Dual ℝ L.ker := A.flip
  have ti : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    change T z = 0 at hz
    change z = 0
    by_contra nz
    obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr nz)
    have ann (x : X) : (l.comp L.range.mkQL) (L x) = 0 := by
      change l (Submodule.Quotient.mk (L x)) = 0
      have h : (Submodule.Quotient.mk (L x) : Y ⧸ L.range) = 0 :=
        (Submodule.Quotient.mk_eq_zero L.range).mpr ⟨x,rfl⟩
      rw [h,map_zero]
    obtain ⟨g,hg⟩ := reg _ ann
    have kg : L g = 0 := sep _ fun x => by rw [symm,← hg,ann]
    have h : l z = 0 := by
      obtain ⟨y,rfl⟩ := L.range.mkQ_surjective z
      exact (hg y).trans (DFunLike.congr_fun hz (⟨g,kg⟩ : L.ker))
    exact (norm_ne_zero_iff.mpr nz) (hl.symm.trans h)
  let : FiniteDimensional ℝ (Y ⧸ L.range) := FiniteDimensional.of_injective T ti
  refine ⟨inferInstance,le_antisymm ?_ ?_⟩
  · simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective ai
  · simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective ti

end PlasmaLean.Circular.CoilControl
