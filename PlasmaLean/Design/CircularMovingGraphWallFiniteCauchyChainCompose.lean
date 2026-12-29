/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainDerivative
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainOrder

/-! # Nonlinear composition preserves the complete eight-derivative bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Chain

variable {K : Set Space} {F : Space × (ι → ℝ) → ℝ}

private theorem Coefficient.base (a : Coefficient K F)
    (h : ∀ i, Controlled (fun o x => u o x i)) :
    AtOrder 0 (along F u) :=
  ⟨a.square (sup_value h),fun _ => a.sup (sup_value h)⟩

private theorem Coefficient.next (a : Coefficient K F)
    (h : ∀ i, Controlled (fun o x => u o x i))
    (w : List (Fin 3)) (d : Fin 3) (q : w.length + 1 ≤ 8)
    (ih : ∀ {P : Space × (ι → ℝ) → ℝ}, Coefficient K P →
      ∀ v : List (Fin 3), v.length ≤ w.length → AtOrder v.length (spatial v (along P u))) :
    AtOrder (w++[d]).length (spatial (w++[d]) (along F u)) := by
  let B := fun j => along (directional F (axis j)) u
  let U := fun j => spatial [d] (fun o x => u o x j)
  let P := fun j => B j * U j
  have cb (j : ι) : ∀ o, ContDiff ℝ ∞ (B j o) :=
    ((a.direction (axis j)).sup (sup_value h)).smooth
  have cp (j : ι) : ∀ o, ContDiff ℝ ∞ (P j o) :=
    fun o => (cb j o).mul (smooth_dx d ((h j).smooth o))
  have c : ∀ o, ContDiff ℝ ∞ (fun x => ∑ j, P j o x) :=
    fun o => ContDiff.sum fun j _ => cp j o
  have z := a.direction (coordVec d,0)
  have b := ih z w le_rfl
  rw [spatial_last,a.chain (sup_value h)]
  change AtOrder (w++[d]).length
    (spatial w (along (directional F (coordVec d,0)) u +
      (fun o x => ∑ j, P j o x)))
  rw [spatial_plus w (z.sup (sup_value h)).smooth c,
    spatial_sum Finset.univ (F := P) w (fun j _ => cp j)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  refine AtOrder.add ⟨b.square,fun y => b.small (by omega)⟩ ?_
  exact AtOrder.sum Finset.univ (F := fun j => spatial w (P j))
    fun j _ => multiply_by_dx (cb j) (h j) w d q (ih (a.direction (axis j)))

private theorem by_order (h : ∀ i, Controlled (fun o x => u o x i)) (n : ℕ)
    (a : Coefficient K F) (w : List (Fin 3)) (r : w.length ≤ n) (m : w.length ≤ 8) :
    AtOrder w.length (spatial w (along F u)) := by
  induction n generalizing F w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero r)]
    exact a.base h
  | succ n ih =>
    cases w using List.reverseRecOn with
    | nil => exact a.base h
    | append_singleton s d =>
      simp only [List.length_append,List.length_cons,List.length_nil] at r m
      exact a.next h s d m (fun z v b => ih z v (by omega) (by omega))

theorem Coefficient.controlled (a : Coefficient K F)
    (h : ∀ i, Controlled (fun o x => u o x i)) : Controlled (along F u) :=
  ⟨fun w b => (by_order h 8 a w b b).square,
    fun w b => (by_order h 5 a w b (by omega)).small b⟩

end Chain

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
