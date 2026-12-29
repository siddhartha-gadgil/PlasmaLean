/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitRegular

/-! # From two-sided approximations to a classical solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

namespace Family

variable (g : Family A f T C) {w : Word} {i : ι}

theorem solves (a : Localized A) : Solves A f T g.solution := by
  refine ⟨g.initial,fun _ ht => g.smooth a ht,?_⟩
  intro t ht x i
  change deriv (fun s => g.value i [] s x) t = _
  rw [(g.time a i ht x).deriv]
  unfold rate flux data
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  change A b i j x (g.solution t x) * g.value j [b] t x =
    A b i j x (g.solution t x) * fderiv ℝ (g.value j [] t) x (coordVec b)
  rw [(g.spatial j (w := []) (by simp) ht x).fderiv,grad,gradient_coord]

end Family

end Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}

/-- Uniform bounds for the smooth two-sided explicit centered scheme
yield a jointly C² solution on the whole open time window. -/
theorem limit (a : Localized A) (h : Approximable A f) : Solvable A f := by
  obtain ⟨T,C,⟨g⟩⟩ := Limit.family_of h
  exact ⟨T,g.duration,g.solution,g.solves a⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
