/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyDepend
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyExistence

/-! # Uniform local well-posedness on the smooth energy sublevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

/-- Jointly C² local solutions on a common positive time window for
the complete smooth energy sublevel. On this window solutions are
unique by `Solves.unique`. Pointwise convergence to a launch in this
sublevel suffices for joint convergence of the spatial four-jet at
moving observation points and times. -/
theorem Symmetric.wellposed (a : Symmetric A ν) (R : ℝ) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ U : Sublevel ν R → ℝ → Profile ι,
      (∀ f, Solves A f.val T (U f) ∧ UniformJets (U f) T C) ∧ ContinuousJets U T :=
  a.uniform_step.wellposed a R

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
