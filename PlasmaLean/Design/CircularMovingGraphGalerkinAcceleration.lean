/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGalerkinFlow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Acceleration from the finite-dimensional variational equation -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Injectivity of the kinetic embedding makes the mass form an isomorphism
onto the algebraic dual. The force form need not be positive. -/
theorem galerkin_acceleration (J : X →ₗ[ℝ] Y) (inj : Function.Injective J)
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) :
    ∃ A : X →L[ℝ] X, ∀ x y, ⟪J (A x), J y⟫ = -B x y := by
  let M : X →ₗ[ℝ] X →ₗ[ℝ] ℝ := (innerₗ Y).compl₁₂ J J
  have mi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    have z : ⟪J x,J x⟫ = 0 := congrArg (fun f : X →ₗ[ℝ] ℝ => f x) hx
    apply inj
    rw [map_zero]
    exact inner_self_eq_zero.mp z
  let e := LinearEquiv.ofInjectiveOfFinrankEq M mi Subspace.dual_finrank_eq.symm
  refine ⟨(e.symm.toLinearMap.comp (-B)).toContinuousLinearMap,?_⟩
  intro x y
  exact congrArg (fun f : X →ₗ[ℝ] ℝ => f y) (e.apply_symm_apply ((-B) x))

/-- A global solution to the finite-dimensional weak equation for every
initial displacement and velocity in the trial space. -/
theorem variational_flow (J : X →ₗ[ℝ] Y) (inj : Function.Injective J)
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (u₀ v₀ : X) :
    ∃ u v a : ℝ → X, u 0 = u₀ ∧ v 0 = v₀ ∧
      (∀ t, HasDerivAt u (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
      ∀ t y, ⟪J (a t), J y⟫ = -B (u t) y := by
  obtain ⟨A,eq⟩ := galerkin_acceleration J inj B
  obtain ⟨u,v,p,q,du,dv⟩ := galerkin_flow A u₀ v₀
  exact ⟨u,v,A ∘ u,p,q,du,dv,fun t => eq (u t)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
