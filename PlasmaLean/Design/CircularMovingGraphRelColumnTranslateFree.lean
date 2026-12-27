/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateStep
public import PlasmaLean.Design.CircularMovingGraphRelColumnDivergence
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionFields

/-! # The released incident step in the kinetic force -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {K : Set (ℝ × Y)} {F : ℝ × Y → ℝ}

/-- The change in the incoming force with the momentum held fixed at
the translated momentum. The electric and magnetic terms travel on the
same two characteristics. -/
def incoming (e : ℝ) (H : ℝ → Space) (i : Fin 6) (x : ℝ × ℝ) (p : Space) :=
  Change.force e (Line.electric H 0 x) (Line.magnetic H 0 x) i p

def jump (e : ℝ) (H : ℝ → Space) (i : Fin 6) (z : ℝ × Y) (u : Y) :=
  incoming e H i (z.1,z.2.1) (z.2.2-u.2) -
    incoming e H i (z.1,z.2.1-u.1) (z.2.2-u.2)

theorem step_const {A B : Space} (h : ∀ z, H z = if z < 0 then A else B)
    {x y ρ : ℝ} (l : ρ < |x|) (m : ‖y‖ ≤ ρ) : H (x-y) = H x := by
  rw [h,h]
  rw [Real.norm_eq_abs] at m
  rcases lt_abs.mp l with a | a
  · rw [ite_eq_right (by linarith [(abs_le.mp m).2]),ite_eq_right (by linarith [abs_nonneg y])]
  rw [ite_eq_left (by linarith [(abs_le.mp m).1]),ite_eq_left (by linarith [abs_nonneg y])]

theorem jump_bound {A B : Space} (h : ∀ z, H z = if z < 0 then A else B)
    (b : ∀ x, ‖H x‖ ≤ D) (e : ℝ) (i : Fin 6) (z : ℝ × Y) (u : Y)
    {ρ : ℝ} (p : ‖u.1‖ ≤ ρ) :
    ‖jump e H i z u‖ ≤ 2 * (‖charges e i‖ * (D+D)) * front ρ z := by
  have j : Line.Incident H D := by
    refine ⟨?_,b⟩
    rw [funext h]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have l (x : ℝ × ℝ) (q : Space) : ‖incoming e H i x q‖ ≤ ‖charges e i‖ * (D+D) := by
    obtain ⟨a,c⟩ := Kinetic.incident_bound j x
    unfold incoming Change.force
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add a ((norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (Average.V_bound (masses_pos i) _)).trans c)))) (norm_nonneg _)
  unfold front strip
  dsimp only
  split_ifs with f
  · rw [mul_one,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (l _ _) (l _ _))
  have a := step_const h (lt_of_not_ge (not_or.mp f).1) p
  have c := step_const h (lt_of_not_ge (not_or.mp f).2) p
  rw [show z.2.1-z.1-u.1 = z.2.1-u.1-z.1 by ring] at a
  rw [show z.2.1+z.1-u.1 = z.2.1-u.1+z.1 by ring] at c
  simp [jump,incoming,Line.electric,Line.magnetic,Line.p₀,Line.m₀,Line.p₁,Line.m₁,Line.normal,
    Line.mode,Line.driven,a,c]

theorem force_meas (e : ℝ) (i : Fin 6) {E B : ℝ × ℝ → Space}
    (m : Measurable E) (n : Measurable B) :
    Measurable (fun y : (ℝ × ℝ) × Space => Change.force e (E y.1) (B y.1) i y.2) := by
  have a := (Average.V_smooth (masses_pos i)).continuous
  have j := (show Continuous (fun u : Space × Space => cross u.1 u.2) from
    (crossBilinear.continuous.comp continuous_fst).clm_apply continuous_snd).measurable
  exact (measurable_const (a:=charges e i)).smul ((m.comp measurable_fst).add (j.comp
    ((a.measurable.comp measurable_snd).prodMk (n.comp measurable_fst))))

theorem jump_meas (e : ℝ) (i : Fin 6) (m : Measurable (Line.electric H 0))
    (n : Measurable (Line.magnetic H 0)) :
    Measurable (Function.uncurry (jump e H i)) := by
  unfold Function.uncurry jump incoming
  generalize Line.electric H 0 = E at m ⊢
  generalize Line.magnetic H 0 = B at n ⊢
  have f := force_meas e i m n
  have a : Measurable (fun w : (ℝ × Y) × Y => w.1.1) := measurable_fst.fst
  have b : Measurable (fun w : (ℝ × Y) × Y => w.1.2.1) := measurable_fst.snd.fst
  have p : Measurable (fun w : (ℝ × Y) × Y => w.1.2.2-w.2.2) :=
    measurable_fst.snd.snd.sub measurable_snd.snd
  apply Measurable.sub
  · exact f.comp ((a.prodMk b).prodMk p)
  exact f.comp ((a.prodMk (b.sub measurable_snd.fst)).prodMk p)

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
