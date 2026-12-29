/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyPairing

/-! # The first variation of energy with frozen metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {Ω : Type} {u : Ω → Profile ι} {h : Ω → ℝ} {w : List (Fin 3)}

theorem symm_sum (P : ι → Fin 3 → ι → ℝ) :
    (∑ i, ∑ a, ∑ j, (P i a j + P j a i)) =
    ∑ i, 2 * ∑ a, ∑ j, P i a j := by
  simp_rw [two_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

theorem work_bound (s : Symmetric A ν) (c : RegularFamily u)
    (p : ∀ o, 0 < h o) (l : w.length ≤ 8) :
    Bounded (fun o => ∑ i, 2 * work A ν h u w i o) := by
  have b : Bounded (fun o => ∑ i, ∑ a, ∑ j, (piece A ν h u w a i j o +
      piece A ν h u w a j i o)) :=
    Bounded.sum _ (F:=fun i o => ∑ a, ∑ j, (piece A ν h u w a i j o +
      piece A ν h u w a j i o)) fun i _ =>
    Bounded.sum _ (F:=fun a o => ∑ j, (piece A ν h u w a i j o +
      piece A ν h u w a j i o)) fun a _ =>
    Bounded.sum _ (F:=fun j o => piece A ν h u w a i j o +
      piece A ν h u w a j i o) fun j _ => paired_piece s c p l a i j
  refine Eq.mp (congrArg Bounded ?_) b
  funext o
  simp_rw [work_eq s c h l]
  exact symm_sum (fun i a j => piece A ν h u w a i j o)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
