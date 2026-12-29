/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyUniformCaps
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChannels
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterate

/-! # The family of all signed steps on a fixed energy sublevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Uniform

/-- No energy positivity assumption is required of the ceiling. An
empty sublevel gives an empty family. -/
structure Trial (ν : ι → (ι → ℝ) → ℝ) (R : ℝ) where
  input : Profile ι
  smooth : ContDiff ℝ ∞ input
  compact : HasCompactSupport input
  sublevel : energy ν input ≤ R
  step : ℝ
  allowed : step ∈ Ioc (0:ℝ) 1
  signed : ℝ
  clock : |signed| = step^2

variable {R : ℝ}

theorem regular (a : Symmetric A ν) (R : ℝ) :
    RegularFamily (Trial.input (ν := ν) (R := R)) :=
  a.control (u := Trial.input (ν := ν) (R := R)) Trial.smooth Trial.compact Trial.sublevel

/-- Scalar conversion from a two-sided divided-difference bound to the
energy inequality used in the iteration. -/
theorem increment {h δ x y C : ℝ} (p : 0 < h) (d : |δ| = h^2)
    (b : |(y-x)/δ| ≤ C) : y ≤ x + C*h^2 := by
  rw [abs_div,d] at b
  have e := (le_abs_self _).trans ((div_le_iff₀ (sq_pos_of_pos p)).mp b)
  linarith

theorem bounds (a : Symmetric A ν) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ z : Trial ν R,
      (∀ w : List (Fin 3), w.length ≤ 5 → ∀ i x,
        |D w (fun y => z.input y i) x| ≤ C) ∧
      ∀ w : List (Fin 3), w.length ≤ 4 → ∀ i x,
        |D w (fun y => rhs A z.step z.input y i) x| ≤ C := by
  have c := regular a R
  have p (z : Trial ν R) := z.allowed.1
  obtain ⟨B,b,m⟩ := cap (F := state (Trial.input (ν := ν) (R := R))) (n := 5)
    (fun w l i => (c i).small w l)
  obtain ⟨D,_,q⟩ := cap (F := rate A Trial.step (Trial.input (ν := ν) (R := R))) (n := 4)
    (fun _ l => rate_sup a.toLocalized c p l)
  refine ⟨max B D,b.trans (le_max_left _ _),?_⟩
  intro z
  exact ⟨fun w l i x => (m w l i z x).trans (le_max_left _ _),
    fun w l i x => (q w l i z x).trans (le_max_right _ _)⟩

end Uniform

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
