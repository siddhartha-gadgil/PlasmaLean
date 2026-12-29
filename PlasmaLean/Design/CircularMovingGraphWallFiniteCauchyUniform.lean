/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyUniformSublevel

/-! # The family estimate closes the uniform advance and classical limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

open Hyperbolic.Uniform

/-- One divided energy estimate for arbitrary families yields a common
one-step constant for every initial profile, mesh and sign in the energy
sublevel. -/
theorem Symmetric.advance (a : Symmetric A ν)
    (inc : ∀ {Ω : Type} {u : Ω → Profile ι} {h δ : Ω → ℝ}, RegularFamily u →
      (∀ o, 0 < h o) → (∀ o, h o ≤ 1) → (∀ o, |δ o| = h o^2) →
      Bounded (fun o =>
        (energy ν (u o + δ o • rhs A (h o) (u o)) - energy ν (u o))/δ o)) :
    Advance A (energy ν) := by
  constructor
  intro R
  obtain ⟨B,_,b⟩ := bounds a R
  obtain ⟨D,_,d⟩ := inc (u := Trial.input (ν := ν) (R := R))
    (h := Trial.step) (δ := Trial.signed) (Uniform.regular a R)
    (fun z => z.allowed.1) (fun z => z.allowed.2) Trial.clock
  let C := max 1 (max B D)
  have m : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have n : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro f cf kf r h hh
  let z : Trial ν R := ⟨f,cf,kf,r,h,hh,h^2,abs_of_nonneg (sq_nonneg h)⟩
  refine ⟨fun w l i x => ((b z).1 w l i x).trans m,
    fun w l i x => ((b z).2 w l i x).trans m,?_⟩
  intro δ hδ
  exact increment hh.1 hδ ((d ⟨f,cf,kf,r,h,hh,δ,hδ⟩).trans n)

theorem Symmetric.solve (a : Symmetric A ν)
    (inc : ∀ {Ω : Type} {u : Ω → Profile ι} {h δ : Ω → ℝ}, RegularFamily u →
      (∀ o, 0 < h o) → (∀ o, h o ≤ 1) → (∀ o, |δ o| = h o^2) →
      Bounded (fun o =>
        (energy ν (u o + δ o • rhs A (h o) (u o)) - energy ν (u o))/δ o))
    {f : Profile ι} (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) :
    Solvable A f :=
  (a.advance inc).solve a.toLocalized cf kf

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
