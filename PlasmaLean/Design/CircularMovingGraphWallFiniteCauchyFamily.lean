/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchySupport

/-! # Uniform bounds for families of smooth spatial functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

structure Sup (f : Ω → Space → ℝ) : Prop where
  smooth : ∀ o, ContDiff ℝ ∞ (f o)
  bound : ∃ C ≥ (0:ℝ), ∀ o x, |f o x| ≤ C

structure Square (f : Ω → Space → ℝ) : Prop where
  smooth : ∀ o, ContDiff ℝ ∞ (f o)
  compact : ∀ o, HasCompactSupport (f o)
  bound : ∃ C ≥ (0:ℝ), ∀ o, mass (f o) ≤ C

theorem Sup.add (u : Sup f) (v : Sup g) : Sup (f+g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  exact ⟨fun o => (u.smooth o).add (v.smooth o),A+B,add_nonneg p q,
    fun o x => (abs_add_le _ _).trans (add_le_add (a o x) (b o x))⟩

theorem Sup.mul (u : Sup f) (v : Sup g) : Sup (f*g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  refine ⟨fun o => (u.smooth o).mul (v.smooth o),A*B,mul_nonneg p q,fun o x => ?_⟩
  exact (abs_mul _ _).trans_le (mul_le_mul (a o x) (b o x) (abs_nonneg _) p)

theorem Sup.const (a : ℝ) : Sup (fun _ : Ω => fun _ => a) :=
  ⟨fun _ => contDiff_const,|a|,abs_nonneg _,fun _ _ => le_rfl⟩

theorem Square.add (u : Square f) (v : Square g) : Square (f+g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  refine ⟨fun o => (u.smooth o).add (v.smooth o),fun o => (u.compact o).add (v.compact o),
    2*(A+B),by positivity,?_⟩
  exact fun o => (mass_add (u.smooth o).continuous (u.compact o) (v.smooth o).continuous
    (v.compact o)).trans (mul_le_mul_of_nonneg_left (add_le_add (a o) (b o)) (by norm_num))

theorem Sup.mul_square (u : Sup f) (v : Square g) : Square (f*g) := by
  obtain ⟨A,p,a⟩ := u.bound
  obtain ⟨B,q,b⟩ := v.bound
  refine ⟨fun o => (u.smooth o).mul (v.smooth o),fun o => (v.compact o).mul_left,
    A^2*B,by positivity,?_⟩
  exact fun o => (mass_mul (v.smooth o).continuous (v.compact o)
    (u.smooth o).continuous (a o)).trans (mul_le_mul_of_nonneg_left (b o) (sq_nonneg _))

theorem Square.mul_sup (u : Square f) (v : Sup g) : Square (f*g) :=
  mul_comm g f ▸ v.mul_square u

theorem Square.zero : Square (0 : Ω → Space → ℝ) :=
  ⟨fun _ => contDiff_const,fun _ => HasCompactSupport.zero,0,le_rfl,
    fun _ => by simp [mass]⟩

theorem Square.neg (u : Square f) : Square (-f) := by
  simpa only [neg_one_mul] using
    (show Square ((-1 : Ω → Space → ℝ)*f) from (Sup.const (-1)).mul_square u)

theorem Square.sub (u : Square f) (v : Square g) : Square (f-g) :=
  sub_eq_add_neg f g ▸ u.add v.neg

theorem Square.shift (u : Square f) (b : Ω → Space) :
    Square (fun o x => f o (x + b o)) := by
  obtain ⟨A,p,a⟩ := u.bound
  exact ⟨fun o => (u.smooth o).comp (contDiff_id.add contDiff_const),
    fun o => compact_shift (u.compact o) _,A,p,fun o => (mass_shift _ _).trans_le (a o)⟩


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
