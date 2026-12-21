/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilSource
public import PlasmaLean.Sanity.FilamentVacuum
public import PlasmaLean.Theory.Fields.CylAlgebra

/-! # Vacuum in the complement of all the filaments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Vacuum

theorem filament_vacuum {K : Set Space} {N : ℕ} {γ : Fin N → ℝ → Space}
    (μ : ℝ) (b : Fin N → ℝ) (ok : ∀ i, LoopOK K (γ i)) :
    K ⊆ (⋃ i, range (γ i))ᶜ ∧
    VacuumField (⋃ i, range (γ i))ᶜ
      (fun y => ∑ i, filamentField μ (b i) (γ i) 0 (2*π) y) := by
  have op : IsOpen (⋃ i, range (γ i))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (ok i).compact.isClosed).isOpen_compl
  constructor
  · intro x hx m
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp m
    exact (ok i).2.2.2.1 t hx
  apply VacuumField.sum Finset.univ (F := fun i => filamentField μ (b i) (γ i) 0 (2*π)) op
  intro i _
  apply Sanity.filamentField_vacuumField' _ _ _ _ _ op
  · exact fun t _ => (ok i).1.differentiable (by simp) t
  · exact ((ok i).1.continuous_deriv (by simp)).continuousOn
  · exact fun x hx t _ => sub_ne_zero.mpr (fun e => hx (mem_iUnion.mpr ⟨i,t,e.symm⟩))
  · simpa using ((ok i).2.1 0).symm

end PlasmaLean.Circular.CoilControl
