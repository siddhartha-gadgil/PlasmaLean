/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterateUniform
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimit

/-! # Classical existence from one-step control on energy sublevels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {E : Profile ι → ℝ} {f : Profile ι}

/-- A mesh-independent one-step estimate on every energy sublevel
suffices for local existence from every smooth compactly supported datum.
The solution is jointly C² on a two-sided time interval. -/
theorem Advance.solve (e : Advance A E) (a : Localized A)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) : Solvable A f :=
  limit a (e.approximate a cf kf)

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
