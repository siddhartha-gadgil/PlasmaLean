/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Selecting a finite set of independent coil responses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Submodule

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If the available fields detect every functional in the cokernel of the shape
derivative, finitely many of them give a basis of the quotient by its range. -/
theorem select_controls (F : Submodule ℝ Y) (closed : IsClosed (F : Set Y))
    [FiniteDimensional ℝ (Y ⧸ F)] (D : H →L[ℝ] Y) (S : Set H)
    (ann : ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ F, ℓ y = 0) → (∀ h ∈ S, ℓ (D h) = 0) → ℓ = 0) :
    ∃ t : Finset H, (↑t : Set H) ⊆ S ∧ LinearIndependent ℝ (fun h : ↥t => F.mkQ (D h)) ∧
      Submodule.span ℝ ((F.mkQ ∘ D) '' (↑t : Set H)) = ⊤ := by
  classical
  let : IsClosed (F : Set Y) := closed
  let v : H → Y ⧸ F := F.mkQ ∘ D
  have full : Submodule.span ℝ (v '' S) = ⊤ := by
    by_contra bad
    obtain ⟨f,ne,hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr bad) inferInstance
    let g : (Y ⧸ F) →L[ℝ] ℝ := ⟨f,f.continuous_of_finiteDimensional⟩
    have eq : g.comp F.mkQL = 0 := by
      apply ann
      · intro y hy
        change g (Submodule.Quotient.mk y) = 0
        rw [(Submodule.Quotient.mk_eq_zero F).mpr hy, map_zero]
      intro h hh
      have hmem : f (v h) ∈ Submodule.map f (Submodule.span ℝ (v '' S)) :=
        ⟨_,Submodule.subset_span (mem_image_of_mem v hh),rfl⟩
      rw [hf] at hmem
      exact hmem
    apply ne
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := F.mkQ_surjective z
    exact DFunLike.congr_fun eq y
  obtain ⟨ι,a,_,sp,li⟩ := exists_linearIndependent' ℝ (S.domRestrict v)
  let b : ι → H := fun i => a i
  let : Finite ι := li.finite
  have fin := Set.finite_range b
  have indep : LinearIndependent ℝ ((Set.range b).domRestrict v) := by
    choose c hc using (fun x : Set.range b => x.property)
    have inj : Function.Injective c := by
      intro x y e
      exact Subtype.ext ((hc x).symm.trans ((congrArg b e).trans (hc y)))
    have eq : (Set.range b).domRestrict v = (S.domRestrict v ∘ a) ∘ c := by
      funext x
      exact congrArg v (hc x).symm
    rw [eq]
    exact li.comp _ inj
  refine ⟨fin.toFinset, ?_, ?_, ?_⟩
  · rw [fin.coe_toFinset]
    rintro _ ⟨i,rfl⟩
    exact (a i).property
  · change LinearIndependent ℝ ((↑fin.toFinset : Set H).domRestrict v)
    rwa [fin.coe_toFinset]
  · rw [fin.coe_toFinset, ← Set.range_comp]
    rw [Set.range_domRestrict,full] at sp
    exact sp

end PlasmaLean.Circular.CoilControl
