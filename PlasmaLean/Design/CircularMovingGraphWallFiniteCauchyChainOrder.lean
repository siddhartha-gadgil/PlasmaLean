/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyCommutator

/-! # Derivative-order bookkeeping for coefficient products -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Chain

variable {f g : Ω → Space → ℝ} {m n : ℕ}

structure AtOrder (n : ℕ) (f : Ω → Space → ℝ) : Prop where
  square : Square f
  small : n ≤ 5 → Sup f

theorem AtOrder.add (a : AtOrder n f) (b : AtOrder n g) :
    AtOrder n (f+g) :=
  ⟨a.square.add b.square,fun q => (a.small q).add (b.small q)⟩

theorem AtOrder.sum {κ : Type*} (S : Finset κ) {F : κ → Ω → Space → ℝ}
    (h : ∀ i ∈ S, AtOrder n (F i)) : AtOrder n (fun o x => ∑ i ∈ S, F i o x) :=
  ⟨Square.sum S (fun i hi => (h i hi).square),
    fun q => Sup.sum S (fun i hi => (h i hi).small q)⟩

theorem AtOrder.product (a : AtOrder n f) (b : AtOrder m g) (h : n+m ≤ 8) :
    AtOrder (n+m) (f*g) := by
  refine ⟨?_,fun q => (a.small (by omega)).mul (b.small (by omega))⟩
  by_cases k : n ≤ 5
  · exact (a.small k).mul_square b.square
  · exact a.square.mul_sup (b.small (by omega))

theorem at_order (a : Controlled f) (w : List (Fin 3)) (h : w.length ≤ 8) :
    AtOrder w.length (spatial w f) :=
  ⟨a.sq w h,a.small w⟩

theorem spatial_plus (w : List (Fin 3))
    (a : ∀ o, ContDiff ℝ ∞ (f o)) (b : ∀ o, ContDiff ℝ ∞ (g o)) :
    spatial w (f+g) = spatial w f + spatial w g :=
  funext fun o => D_add w (a o) (b o)

theorem multiply_by_dx (a : ∀ o, ContDiff ℝ ∞ (f o)) (b : Controlled g)
    (w : List (Fin 3)) (d : Fin 3) (h : w.length + 1 ≤ 8)
    (q : ∀ v : List (Fin 3), v.length ≤ w.length → AtOrder v.length (spatial v f)) :
    AtOrder (w.length+1) (spatial w (f * spatial [d] g)) := by
  apply product (g := spatial [d] g) w a (fun o => smooth_dx d (b.smooth o)) AtOrder.add
  intro v t ht
  rw [← spatial_last]
  have e := (q v (by omega)).product
    (at_order b (t++[d]) (by simp; omega)) (by simp; omega)
  rwa [show v.length + (t++[d]).length = w.length+1 by simp; omega] at e

end Chain

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
