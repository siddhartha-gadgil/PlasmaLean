/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyData

/-! # One-step control uniform on energy sublevels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {E : Profile ι → ℝ} {f : Profile ι}

/-- The same constant controls the jets, the jets of the increment,
and the changes of energy in both directions of time. -/
structure Advance (A : Coeff ι) (E : Profile ι → ℝ) : Prop where
  uniform : ∀ R : ℝ, ∃ C > (0:ℝ), ∀ u : Profile ι, ContDiff ℝ ∞ u →
    HasCompactSupport u → E u ≤ R → ∀ h ∈ Ioc (0:ℝ) 1,
      (∀ w : List (Fin 3), w.length ≤ 5 → ∀ i x, |D w (fun y => u y i) x| ≤ C) ∧
      (∀ w : List (Fin 3), w.length ≤ 4 → ∀ i x, |D w (fun y => rhs A h u y i) x| ≤ C) ∧
      ∀ δ : ℝ, |δ| = h^2 → E (u + δ • rhs A h u) ≤ E u + C*h^2

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
