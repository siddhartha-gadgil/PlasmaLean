/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamily

/-! # A finite expansion of the derivative of a product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

variable {P : (Ω → Space → ℝ) → Prop}

theorem add_series {κ : Type*} (S : Finset κ) (F : κ → Ω → Space → ℝ)
    (z : P 0) (add : ∀ {f g}, P f → P g → P (f+g)) (h : ∀ i ∈ S, P (F i)) :
    P (fun o x => ∑ i ∈ S, F i o x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact z
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h _ (Finset.mem_insert_self _ _)) (ih (fun i hi =>
      h _ (Finset.mem_insert_of_mem hi)))

theorem Sup.sum {κ : Type*} (S : Finset κ) {F : κ → Ω → Space → ℝ}
    (h : ∀ i ∈ S, Sup (F i)) : Sup (fun o x => ∑ i ∈ S, F i o x) :=
  add_series S F (Sup.const 0) Sup.add h

theorem Square.sum {κ : Type*} (S : Finset κ) {F : κ → Ω → Space → ℝ}
    (h : ∀ i ∈ S, Square (F i)) : Square (fun o x => ∑ i ∈ S, F i o x) :=
  add_series S F Square.zero Square.add h

def spatial (w : List (Fin 3)) (f : Ω → Space → ℝ) : Ω → Space → ℝ :=
  fun o => D w (f o)

theorem spatial_last (w : List (Fin 3)) (a : Fin 3) (f : Ω → Space → ℝ) :
    spatial (w ++ [a]) f = spatial w (spatial [a] f) :=
  funext fun _ => last ..

theorem spatial_mul (w : List (Fin 3)) (a : Fin 3)
    (cf : ∀ o, ContDiff ℝ ∞ (f o)) (cg : ∀ o, ContDiff ℝ ∞ (g o)) :
    spatial (w ++ [a]) (f*g) =
      spatial w (spatial [a] f * g) + spatial w (f * spatial [a] g) := by
  funext o
  change D (w ++ [a]) (f o * g o) = _
  rw [last,dx_mul a (cf o) (cg o),D_add (f := dx a (f o) * g o)
    (g := f o * dx a (g o)) w ((smooth_dx a (cf o)).mul (cg o))
    ((cf o).mul (smooth_dx a (cg o)))]
  rfl

theorem product (w : List (Fin 3))
    (cf : ∀ o, ContDiff ℝ ∞ (f o)) (cg : ∀ o, ContDiff ℝ ∞ (g o))
    (add : ∀ {f g}, P f → P g → P (f+g))
    (h : ∀ v t : List (Fin 3), v.length + t.length = w.length →
      P (spatial v f * spatial t g)) :
    P (spatial w (f*g)) := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => exact h [] [] rfl
  | append_singleton w a ih =>
    rw [spatial_mul w a cf cg]
    apply add
    · apply ih (f := spatial [a] f) (fun o => smooth_dx a (cf o)) cg
      intro v t ht
      rw [←spatial_last]
      apply h
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    apply ih (g := spatial [a] g) cf (fun o => smooth_dx a (cg o))
    intro v t ht
    rw [←spatial_last]
    apply h
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
