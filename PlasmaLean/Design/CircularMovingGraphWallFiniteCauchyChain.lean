/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainCompose
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainRate

/-! # Uniform bounds for the composed principal matrices and changing metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

/-- The principal coefficient family has all eight square-integrable
spatial derivatives and all five required pointwise derivative bounds. -/
theorem Localized.controlled (a : Localized A)
    (h : ∀ i, Controlled (fun o x => u o x i)) (d : Fin 3) (i j : ι) :
    Controlled (fun o x => A d i j x (u o x)) := by
  obtain ⟨K,k,s⟩ := a.support
  have q : Chain.Coefficient K (Function.uncurry (A d i j)) :=
    ⟨k,a.smooth d i j,s d i j⟩
  exact q.controlled h

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
