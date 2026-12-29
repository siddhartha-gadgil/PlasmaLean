/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyProduct

/-! # Separating the top derivative without a combinatorial coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

theorem commutator (w : List (Fin 3))
    (cf : ∀ o, ContDiff ℝ ∞ (f o)) (cg : ∀ o, ContDiff ℝ ∞ (g o))
    (h : ∀ v t : List (Fin 3), v.length + t.length = w.length → 0 < v.length →
      Square (spatial v f * spatial t g)) :
    Square (spatial w (f*g) - f * spatial w g) := by
  induction w using List.reverseRecOn generalizing g with
  | nil =>
    change Square (f*g - f*g)
    rw [sub_self]
    exact Square.zero
  | append_singleton w a ih =>
    rw [spatial_mul w a cf cg,spatial_last w a g,add_sub_assoc]
    apply Square.add
    · apply product w (f:=spatial [a] f) (fun o => smooth_dx a (cf o)) cg Square.add
      intro v t ht
      rw [←spatial_last]
      apply h <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    apply ih (g := spatial [a] g) (fun o => smooth_dx a (cg o))
    intro v t ht b
    rw [←spatial_last]
    apply h
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact b

theorem spatial_sum {κ : Type*} (S : Finset κ) {F : κ → Ω → Space → ℝ}
    (w : List (Fin 3)) (h : ∀ i ∈ S, ∀ o, ContDiff ℝ ∞ (F i o)) :
    spatial w (fun o x => ∑ i ∈ S, F i o x) = fun o x => ∑ i ∈ S, spatial w (F i) o x :=
  funext fun o => D_sum (u:=fun i => F i o) w (fun i hi => h i hi o)

/-- Through order five we use pointwise estimates. At higher orders
the square integrals suffice, with at most one high factor per term. -/
structure Controlled (f : Ω → Space → ℝ) : Prop where
  sq : ∀ w : List (Fin 3), w.length ≤ 8 → Square (spatial w f)
  small : ∀ w : List (Fin 3), w.length ≤ 5 → Sup (spatial w f)

theorem Controlled.smooth (h : Controlled f) : ∀ o, ContDiff ℝ ∞ (f o) :=
  (h.small [] (by simp)).smooth


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
