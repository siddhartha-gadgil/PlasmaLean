/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEmbedding

/-! # Eight-derivative symmetrized energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

/-- Every coordinate word of length at most n, including the empty word. -/
def words : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion (fun d => (words n).image (List.cons d)))

@[simp] theorem mem_words {w : List (Fin 3)} {n : ℕ} :
    w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons d w => simp [words,ih]

/-- Unnormalized sum of the weighted square integrals across all
components and spatial derivatives up to order eight. -/
def energy (ν : ι → (ι → ℝ) → ℝ) (u : Profile ι) :=
  ∑ w ∈ words 8, ∑ i, ∫ x, ν i (u x) * D w (fun y => u y i) x ^ 2

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
