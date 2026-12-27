/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarFields

/-! # The weak Maxwell energy law for bounded planar currents and free steps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {W : ℝ → Space} {J : ℝ × ℝ → Space} {D T : ℝ}
    {φ a b : ℝ → ℝ → ℝ}

def Incident (W : ℝ → Space) (D : ℝ) :=
  Measurable W ∧ ∀ x, ‖W x‖ ≤ D

def Current (J : ℝ × ℝ → Space) :=
  ∀ i : Fin 3, Bounded (fun z => J z i)

theorem Incident.coord (w : Incident W D) (i : Fin 3) : Bounded (fun x => W x i) :=
  ⟨((PiLp.continuous_apply 2 _ i).measurable.comp w.1),D,fun x =>
    (PiLp.norm_apply_le _ _).trans (w.2 x)⟩

theorem Incident.neg_coord (w : Incident W D) (i : Fin 3) : Bounded (fun x => -W x i) :=
  ⟨(w.coord i).1.neg,D,fun x => by
    rw [norm_neg]
    exact (PiLp.norm_apply_le _ _).trans (w.2 x)⟩

/-- The energy and Poynting flux of the full field, paired with a
nonstationary test, include exactly the compensating electromagnetic
work. All four transverse waves and the longitudinal mode use the same
real three-component current. -/
theorem maxwell_balance (p : 0 ≤ T) (w : Incident W D) (j : Current J)
    (h : Partials φ a b) (k : Window T φ) (e : ∀ x, φ T x = 0) :
    Balance T (fun z => em (electric W J z) (magnetic W J z) (J z)
      (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2))
      (fun x => (‖transverse (W x)‖^2/2) * φ 0 x) := by
  have v := mode_balance 1 p (w.coord 1) (j 0) h k e
  have r := mode_balance (-1) p (w.neg_coord 1) (j 0) h k e
  have u := mode_balance 1 p (w.neg_coord 0) (j 1) h k e
  have l := mode_balance (-1) p (w.coord 0) (j 1) h k e
  have n := mode_balance 0 p (I:=0) ⟨measurable_const,0,by simp⟩ (j 2) h k e
  refine (((((v.add r).add u).add l).add (n.mul 2)).mul (1/4)).replace ?_ ?_
  · intro z
    exact work_algebra (p₀ W J z) (m₀ W J z) (p₁ W J z) (m₁ W J z)
      (normal J z) (J z) _ _ _
  intro x
  simp [transverse,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  ring

theorem transverse_bound (x : Space) : ‖transverse x‖^2 ≤ ‖x‖^2 := by
  simp [transverse,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  exact sq_nonneg _

/-- The initial magnetic contribution is bounded without any derivative
or support assumption on the incoming tangential profile. -/
theorem maxwell_estimate (p : 0 ≤ T) (w : Incident W D) (j : Current J)
    (h : Partials φ a b) (k : Window T φ) (e : ∀ x, φ T x = 0) (z : ∀ x, 0 ≤ φ 0 x) :
    let f := fun y => em (electric W J y) (magnetic W J y) (J y)
      (φ y.1 y.2) (a y.1 y.2) (b y.1 y.2)
    Integrable f (slab T) ∧
      (∫ y, f y ∂slab T) ≤ (D^2/2) * ∫ x, φ 0 x := by
  have f := maxwell_balance p w j h k e
  refine ⟨f.spaceTime,?_⟩
  rw [f.eq,← integral_const_mul]
  apply integral_mono f.initial ((k.initial p h.cont).const_mul _)
  intro x
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((transverse_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) (w.2 x) _))
    two_pos.le) (z x)

end Line
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
