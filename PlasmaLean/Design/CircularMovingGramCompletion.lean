/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import PlasmaLean.Design.CircularMovingEnergyShift

/-! # The Hilbert completion of a positive energy form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open UniformSpace
open scoped RealInnerProductSpace

universe u
variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The Hilbert norm is determined by the energy. The original vector space
need not carry a topology or be complete for this norm. -/
theorem gram_completion_dense (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, x ≠ 0 → 0 < A x x) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (J : X →ₗ[ℝ] H),
      Function.Injective J ∧ DenseRange J ∧ ∀ x z, A x z = ⟪J z,J x⟫ := by
  let c : InnerProductSpace.Core ℝ X :=
    { inner := fun x z => A x z
      conj_inner_symm := fun x z => symm z x
      re_inner_nonneg := fun x => by
        change 0 ≤ A x x
        by_cases h : x = 0
        · simp [h]
        exact (pos x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra ne
        exact (pos x ne).ne' h }
  let : NormedAddCommGroup X := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ X := .ofCore c.toCore
  let J := (Completion.toComplₗᵢ : X →ₗᵢ[ℝ] Completion X)
  refine ⟨Completion X,inferInstance,inferInstance,inferInstance,J.toLinearMap,
    J.injective,Completion.denseRange_coe,?_⟩
  intro x z
  exact (symm x z).trans (Completion.inner_coe (𝕜 := ℝ) z x).symm

theorem gram_completion (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, x ≠ 0 → 0 < A x x) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (J : X →ₗ[ℝ] H),
      Function.Injective J ∧ ∀ x z, A x z = ⟪J z,J x⟫ := by
  obtain ⟨H,n,s,c,J,inj,_,gram⟩ := gram_completion_dense A symm pos
  exact ⟨H,n,s,c,J,inj,gram⟩

end PlasmaLean.Circular.Construction.Flow.Persist
