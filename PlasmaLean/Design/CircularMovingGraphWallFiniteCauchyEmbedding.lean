/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyMixed

/-! # An elementary Sobolev estimate for smooth compactly supported families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

structure Absolute (f : Ω → Space → ℝ) : Prop where
  int : ∀ o, Integrable (f o)
  bound : ∃ C ≥ (0:ℝ), ∀ o, (∫ x, ‖f o x‖) ≤ C

theorem Absolute.add (u : Absolute f) (v : Absolute g) : Absolute (f+g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  refine ⟨fun o => (u.int o).add (v.int o),A+B,add_nonneg p q,?_⟩
  intro o
  refine le_trans ?_ (add_le_add (a o) (b o))
  rw [←integral_add (u.int o).norm (v.int o).norm]
  exact integral_mono ((u.int o).add (v.int o)).norm ((u.int o).norm.add (v.int o).norm)
    (fun _ => norm_add_le _ _)

theorem Square.product (u : Square f) (v : Square g) : Absolute (f*g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  have h (o) : Integrable (f o * g o) :=
    ((u.smooth o).continuous.mul (v.smooth o).continuous).integrable_of_hasCompactSupport
      (u.compact o).mul_right
  refine ⟨h,A+B,add_nonneg p q,?_⟩
  intro o
  have j := mass_int (u.smooth o).continuous (u.compact o)
  have l := mass_int (v.smooth o).continuous (v.compact o)
  refine le_trans ?_ (add_le_add (a o) (b o))
  unfold mass
  rw [←integral_add j l]
  apply integral_mono (h o).norm (j.add l)
  intro x
  change ‖f o x * g o x‖ ≤ f o x ^ 2 + g o x ^ 2
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [sq_nonneg (f o x + g o x),sq_nonneg (f o x - g o x),
    sq_nonneg (f o x),sq_nonneg (g o x)]

theorem pointwise (u : ∀ w : List (Fin 3), w.length ≤ 3 → Square (spatial w f)) :
    Sup f := by
  have a : Square f := u [] (by simp)
  have b : Absolute (spatial [2,1,0] (f*f)) := by
    apply product _ a.smooth a.smooth Absolute.add
    intro v t h
    change v.length + t.length = 3 at h
    exact (u v (by omega)).product (u t (by omega))
  obtain ⟨C,p,c⟩ := b.bound
  refine ⟨a.smooth,Real.sqrt C,Real.sqrt_nonneg _,fun o x => ?_⟩
  have k := mixed (f := f o * f o) ((a.smooth o).mul (a.smooth o)) (a.compact o).mul_right x
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rw [Pi.mul_apply,←sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at k
  exact k.trans (c o)

theorem control_of_square (h : ∀ w : List (Fin 3), w.length ≤ 8 → Square (spatial w f)) :
    Controlled f := by
  refine ⟨h,?_⟩
  intro w l
  apply pointwise
  intro t k
  have e : spatial t (spatial w f) = spatial (t ++ w) f :=
    funext fun _ => (append ..).symm
  rw [e]
  exact h _ (by rw [List.length_append]; omega)

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
