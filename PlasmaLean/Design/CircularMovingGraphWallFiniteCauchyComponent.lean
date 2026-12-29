/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIncrement

/-! # The signed energy difference at a single coordinate word -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

variable {δ : Ω → ℝ}

def pieceEnergy (ν : ι → (ι → ℝ) → ℝ) (u : Ω → Profile ι) (w : List (Fin 3))
    (i : ι) (o : Ω) :=
  cross (metric ν u i o) (D w (state u i o)) (D w (state u i o))

theorem component_increment (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (q : ∀ o, h o ≤ 1) (d : ∀ o, |δ o| = h o^2)
    (l : w.length ≤ 8) (i : ι) :
    Bounded (fun o =>
      (pieceEnergy ν (step A h δ u) w i o - pieceEnergy ν u w i o)/δ o -
      2 * work A ν h u w i o) := by
  have y := step_square s.toLocalized c p q d l i
  have f := (c i).sq w l
  have v := rate_scaled s.toLocalized c p q l i
  have t := step_metric s c p q d i
  have j := (t.mul_square y).product y
  have k := ((signed_metric s c p d i).mul_square v).product v
  refine Eq.mp (congrArg Bounded ?_) (j.bounded.add k.bounded)
  funext o
  have r : ContDiff ℝ ∞ (rate A h u i o) :=
    (rate_sup s.toLocalized c p (w:=[]) (by simp) i).smooth o
  have nd : δ o ≠ 0 :=
    abs_pos.mp (by rw [d]; exact sq_pos_of_pos (p o))
  exact (increment_integral (m:=metric ν u i o) (n:=metric ν (step A h δ u) i o)
    (f:=D w (state u i o)) (y:=D w (state (step A h δ u) i o))
    (g:=D w (rate A h u i o)) (p o) nd
    (fun x => congrFun (step_diff s.toLocalized c p δ w i o) x)
    ((s.mass_sup (u:=u) c i).smooth o) (f.smooth o) (smooth_D w r) (y.smooth o)
    (f.compact o) (y.compact o) (t.smooth o) (j.int o) (k.int o)).symm


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
