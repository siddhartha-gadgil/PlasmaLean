/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyBounds

/-! # Dependence on continuously varying initial profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

/-- Joint continuity in the family parameter, observation time and
point, including all coordinate derivatives up to order four. -/
def ContinuousJets [TopologicalSpace Ω] (U : Ω → ℝ → Profile ι) (T : ℝ) :=
  ∀ o t, |t| < T → ∀ x i, ∀ w : Word, w.length ≤ 4 →
    ContinuousAt (fun z : Ω × ℝ × Space => jet (U z.1 z.2.1) i w z.2.2) (o,t,x)

omit [Fintype ι] in
theorem ContinuousJets.apply [TopologicalSpace Ω] {U : Ω → ℝ → Profile ι}
    (c : ContinuousJets U T) (o : Ω) (p : |t| < T) (x : Space) :
    ContinuousAt (fun z : Ω × ℝ × Space => U z.1 z.2.1 z.2.2) (o,t,x) :=
  continuousAt_pi.mpr fun i => c o t p x i [] (by simp)

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
