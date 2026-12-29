/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyParts

/-! # An energy bound for the defect in summation by parts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω : Type} {f g : Ω → Space → ℝ}

variable {h : Ω → ℝ} {B : Ω → Space → ℝ}

theorem Sup.shift (u : Sup f) (q : Ω → Space) : Sup (fun o x => f o (x + q o)) := by
  obtain ⟨A,p,a⟩ := u.bound
  exact ⟨fun o => (u.smooth o).comp (contDiff_id.add contDiff_const),A,p,fun o x => a o _⟩

theorem square_defect (p : ∀ o, 0 < h o) (a : Fin 3) (u : Square f) (v : Sup B)
    (d : Sup (spatial [a] B)) : Square (fun o => defect (h o) a (B o) (f o)) := by
  have l := Sup.middle a (h:=fun o => h o/2) (fun o => half_pos (p o)) v.smooth d
  have r := (Sup.const 2⁻¹).mul (l.shift (fun o => (h o/2) • coordVec a))
  have s := (Sup.const 2⁻¹).mul (l.shift (fun o => -((h o/2) • coordVec a)))
  have k := (r.mul_square (u.shift fun o => h o • coordVec a)).add
    (s.mul_square (u.shift fun o => -(h o • coordVec a)))
  refine Eq.mp (congrArg Square ?_) k
  funext o x
  rw [split_defect]
  simp only [Pi.add_apply,Pi.mul_apply,middle,sub_eq_add_neg]

def Bounded (r : Ω → ℝ) := ∃ C ≥ (0:ℝ), ∀ o, |r o| ≤ C

theorem Absolute.bounded (u : Absolute f) : Bounded (fun o => ∫ x, f o x) := by
  obtain ⟨A,p,b⟩ := u.bound
  refine ⟨A,p,fun o => ?_⟩
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (b o)

variable {r s : Ω → ℝ}

theorem Bounded.add (u : Bounded r) (v : Bounded s) : Bounded (r+s) := by
  obtain ⟨A,p,a⟩ := u
  obtain ⟨B,q,b⟩ := v
  exact ⟨A+B,add_nonneg p q,fun o => (abs_add_le _ _).trans (add_le_add (a o) (b o))⟩

theorem Bounded.neg (u : Bounded r) : Bounded (-r) := by
  obtain ⟨A,p,a⟩ := u
  exact ⟨A,p,fun o => (abs_neg _).trans_le (a o)⟩

theorem Bounded.sum {κ : Type*} (S : Finset κ) {F : κ → Ω → ℝ}
    (h : ∀ i ∈ S, Bounded (F i)) : Bounded (fun o => ∑ i ∈ S, F i o) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ => by simp⟩
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
