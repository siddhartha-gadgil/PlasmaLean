/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEnergyCoercive

/-! # Uniform scalar control on a symmetrized energy sublevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

/-- The common energy bound controls the full eight-jet in L² and
the five-jet pointwise. This applies to families of arbitrary size,
with no common assumption on the supports of the initial profiles. -/
theorem Symmetric.control (a : Symmetric A ν) {u : Ω → Profile ι}
    (cf : ∀ o, ContDiff ℝ ∞ (u o)) (kf : ∀ o, HasCompactSupport (u o))
    {R : ℝ} (e : ∀ o, energy ν (u o) ≤ R) (i : ι) :
    Controlled (fun o x => u o x i) := by
  obtain ⟨c,p,b⟩ := a.lower
  refine control_of_square fun w s =>
    ⟨fun o => smooth_D w (contDiff_pi.mp (cf o) i),
      fun o => D_compact w (compact_scalar (kf o) i),max 0 R/c,by positivity,?_⟩
  intro o
  have q := (a.energy_lower (cf o) (kf o) p.le b s i).trans (e o)
  apply (le_div_iff₀ p).mpr
  rw [mul_comm]
  exact q.trans (le_max_right _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
