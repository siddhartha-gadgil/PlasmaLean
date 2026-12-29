/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyGrowthEstimate
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyUniform

/-! # Local classical solutions of symmetric hyperbolic systems -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

theorem Symmetric.uniform_step (a : Symmetric A ν) : Advance A (energy ν) :=
  a.advance (fun c p q d => a.increment c p q d)

/-- Smooth compact launch data admit a classical solution on a nonzero
two-sided time interval. All coefficients have common compact spatial
support and the state-dependent diagonal symmetrizer is uniformly positive. -/
theorem solve {f : Profile ι} (a : Symmetric A ν)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) : Solvable A f :=
  a.solve (fun c p q d => a.increment c p q d) cf kf


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
