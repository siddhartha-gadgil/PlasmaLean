/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEnergy

/-! # Uniform constants over finitely many spatial jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Uniform

private theorem finite_bound {κ : Type*} {F : κ → Ω → Space → ℝ}
    (s : Finset κ) (h : ∀ i ∈ s, Sup (F i)) :
    ∃ C ≥ (0:ℝ), ∀ i ∈ s, ∀ o x, |F i o x| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ e => (Finset.notMem_empty _ e).elim⟩
  | @insert i s _ ih =>
    obtain ⟨C,p,b⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨D,_,d⟩ := (h i (Finset.mem_insert_self i _)).bound
    refine ⟨max C D,p.trans (le_max_left _ _),?_⟩
    intro j hj o x
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (d o x).trans (le_max_right _ _)
    · exact (b j hj o x).trans (le_max_left _ _)

/-- Extract one scalar constant for every parameter, component,
position and coordinate word of a given maximum length. -/
theorem cap {F : ι → Ω → Space → ℝ} {n : ℕ}
    (h : ∀ w : List (Fin 3), w.length ≤ n → ∀ i, Sup (spatial w (F i))) :
    ∃ C ≥ (0:ℝ), ∀ w : List (Fin 3), w.length ≤ n →
      ∀ i o x, |D w (F i o) x| ≤ C := by
  choose B b q using fun i =>
    finite_bound (F := fun w => spatial w (F i)) (words n)
      (fun w hw => h w (mem_words.mp hw) i)
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => b i),?_⟩
  intro w hw i o x
  exact (q i w (mem_words.mpr hw) o x).trans
    (Finset.single_le_sum (f := B) (fun j _ => b j) (Finset.mem_univ i))

end Uniform

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
