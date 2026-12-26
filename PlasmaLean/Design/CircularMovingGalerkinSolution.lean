/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGalerkinSolve
public import PlasmaLean.Design.CircularMovingGalerkinLimit
public import PlasmaLean.Design.CircularMovingAreaContinuous

/-! # Recovering strong displacements from Galerkin bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace


variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

def TrialBound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] ℝ) (P : ℕ → Submodule ℝ W) :=
  ∃ C : ℝ, ∀ n z, z ∈ P n → (∀ x ∈ P n, A x z = f x) → ‖z‖ ≤ C

theorem galerkin_solution (A : (X × Z) →ₗ[ℝ] (X × Z) →ₗ[ℝ] ℝ)
    (pos : ∀ x, x ≠ 0 → 0 < A x x) (symm : ∀ x z, A x z = A z x)
    (ca : ∀ x, Continuous (A x))
    (f : (X × Z) →ₗ[ℝ] ℝ) (cf : Continuous f)
    (P : ℕ → Submodule ℝ (X × Z)) (fd : ∀ n, FiniteDimensional ℝ (P n))
    (mono : Monotone P) (dense : Dense (⋃ n, (P n : Set (X × Z))))
    (bound : TrialBound A f P) :
    ∃ z, ∀ x, A x z = f x := by
  obtain ⟨C,b⟩ := bound
  obtain ⟨u,hu,eq⟩ := galerkin_nested A pos f P fd mono b
  obtain ⟨z,G,hg,le,lim⟩ := weak_cluster_prod u atTop (fun n => (hu n).2.1)
  refine ⟨z,fun x => ?_⟩
  rw [symm]
  apply closure_minimal _ (isClosed_eq (ca z) cf) (dense x)
  intro t ht
  rw [Set.mem_ofPred_eq,symm]
  exact tendsto_nhds_unique (lim ⟨A t,ca t⟩)
    (tendsto_const_nhds.congr' (((eq t ht).filter_mono le).mono fun _ h => h.symm))

end PlasmaLean.Circular.Construction.Flow.Persist
