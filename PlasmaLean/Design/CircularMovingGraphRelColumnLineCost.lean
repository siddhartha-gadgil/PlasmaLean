/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnBounds
public import PlasmaLean.Design.CircularMovingGraphPlanarAllFields

/-! # Electric and magnetic cost before a momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Planar.Line

variable {A t : ℝ} {J : ℝ × ℝ → Space}

theorem modes_bound {X Y : Space}
    (d : |X 0 + Y 1| ≤ A) (e : |X 0 - Y 1| ≤ A)
    (j : |X 1 - Y 0| ≤ A) (k : |X 1 + Y 0| ≤ A)
    (w : |X 2| ≤ A) (z : Y 2 = 0) : ‖X‖ ≤ 2*A ∧ ‖Y‖ ≤ 2*A := by
  have p := (abs_nonneg _).trans w
  have r : ‖X‖^2 + ‖Y‖^2 ≤ 3*A^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [Real.norm_eq_abs,sq_abs,z]
    have sq {x : ℝ} (l : |x| ≤ A) : x^2 ≤ A^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) l 2
    linarith only [sq d,sq e,sq j,sq k,sq w]
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    nlinarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]

theorem line_cost {U : ℝ → Space} {D : ℝ}
    (i : Incident U D) (p : 0 ≤ t) (b : ∀ s ∈ Icc 0 t, ∀ y, ‖J (s,y)‖ ≤ A) (x : ℝ) :
    ‖Planar.Line.electric U J (t,x)‖ ≤ D + 2*(A*t) ∧
    ‖Planar.Line.magnetic U J (t,x)‖ ≤ D + 2*(A*t) := by
  have c (σ : ℝ) (l : Fin 3) :
      |driven σ (fun z => J z l) (t,x)| ≤ A*t := by
    rw [← Real.norm_eq_abs,driven,norm_neg]
    refine (norm_setIntegral_le_of_norm_le_const (C := A) (by finiteness) ?_).trans ?_
    · intro s hs
      exact (PiLp.norm_apply_le _ _).trans (b s ⟨hs.1.le,hs.2⟩ _)
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left p]
  obtain ⟨d,e,j,k,w,z⟩ := driven_modes J (t,x)
  have u := modes_bound (X := Planar.Line.electric 0 J (t,x))
    (Y := Planar.Line.magnetic 0 J (t,x)) (A := A*t)
    (by rw [d]; exact c _ _) (by rw [e]; exact c _ _)
    (by rw [j]; exact c _ _) (by rw [k]; exact c _ _) (by rw [w]; exact c _ _) z
  have l := Planar.Kinetic.incident_bound i (t,x)
  rw [(Planar.Line.split U J (t,x)).1,(Planar.Line.split U J (t,x)).2]
  exact ⟨(norm_add_le ..).trans (add_le_add l.1 u.1),
    (norm_add_le ..).trans (add_le_add l.2 u.2)⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
