/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCompactEquilibrium

/-! # Finite-dimensional Galerkin equations for a positive pressure form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (pos : ∀ x, x ≠ 0 → 0 < A x x)
  (f : X →ₗ[ℝ] ℝ) (P : Submodule ℝ X)

include pos

theorem galerkin_unique {z w : X} (hz : z ∈ P) (hw : w ∈ P)
    (ez : ∀ x ∈ P, A x z = f x) (ew : ∀ x ∈ P, A x w = f x) : z = w := by
  have h := P.sub_mem hz hw
  by_contra ne
  have d := pos (z-w) (sub_ne_zero.mpr ne)
  rw [map_sub,ez _ h,ew _ h,sub_self] at d
  exact lt_irrefl _ d

theorem galerkin_solve [FiniteDimensional ℝ P] :
    ∃ z : X, z ∈ P ∧ ∀ x ∈ P, A x z = f x := by
  let T : P →ₗ[ℝ] Module.Dual ℝ P := A.flip.compl₁₂ P.subtype P.subtype
  have inj : Function.Injective T := by
    intro z w h
    apply Subtype.ext
    by_contra ne
    have p := pos ((z:X)-w) (sub_ne_zero.mpr ne)
    have eq : A ((z:X)-w) z = A ((z:X)-w) w := DFunLike.congr_fun h (z-w)
    rw [map_sub,eq,sub_self] at p
    exact lt_irrefl _ p
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨z,h⟩ := onto (f.comp P.subtype)
  exact ⟨z,z.property,fun x hx => DFunLike.congr_fun h ⟨x,hx⟩⟩

end Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (pos : ∀ x, x ≠ 0 → 0 < A x x)
  (f : X →ₗ[ℝ] ℝ) (P : ℕ → Submodule ℝ X) (fd : ∀ n, FiniteDimensional ℝ (P n))

include pos fd

theorem galerkin_bounded {C : ℝ}
    (bound : ∀ n z, z ∈ P n → (∀ x ∈ P n, A x z = f x) → ‖z‖ ≤ C) :
    ∃ z : ℕ → X, ∀ n, z n ∈ P n ∧ ‖z n‖ ≤ C ∧ ∀ x ∈ P n, A x (z n) = f x := by
  choose z hz eq using fun n => galerkin_solve A pos f (P n)
  exact ⟨z,fun n => ⟨hz n,bound n _ (hz n) (eq n),eq n⟩⟩

theorem galerkin_nested (mono : Monotone P) {C : ℝ}
    (bound : ∀ n z, z ∈ P n → (∀ x ∈ P n, A x z = f x) → ‖z‖ ≤ C) :
    ∃ z : ℕ → X, (∀ n, z n ∈ P n ∧ ‖z n‖ ≤ C ∧ ∀ x ∈ P n, A x (z n) = f x) ∧
      ∀ x ∈ ⋃ n, (P n : Set X), ∀ᶠ n in atTop, A x (z n) = f x := by
  obtain ⟨z,h⟩ := galerkin_bounded A pos f P fd bound
  refine ⟨z,h,fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (h n).2.2 x (mono hn hm)

end PlasmaLean.Circular.Construction.Flow.Persist
