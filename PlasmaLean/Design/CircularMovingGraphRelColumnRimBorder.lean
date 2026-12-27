/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimRemote

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε z L P M : ℝ} {F : Y → ℝ} {v : ℝ → ℝ}

def border (z P η : ℝ) (v : ℝ → ℝ) (x : Y) :=
  beta x.1 * little η v x.2 + distant z x.1 * Variation.cap P v x.2

def price (P : ℝ) :=
  (∫ x, beta x) * (4*(surface + surface*(4^2/2))) +
    (surface * Variation.outer P + volume.real (ball (0:Space) (Variation.outer P)))

theorem price_pos (P : ℝ) : 0 ≤ price P := by
  have := surface_nonneg
  have := Variation.outer_pos P
  have : 0 ≤ ∫ x, beta x := integral_nonneg fun x => (beta_pos _).le
  unfold price
  positivity

theorem border_pos (w : Variation.Weight ε v) (z P η : ℝ) (x : Y) :
    0 ≤ border z P η v x :=
  add_nonneg (mul_nonneg (beta_pos _).le (indicator_nonneg (fun _ _ => w.nonneg _) _))
    (mul_nonneg (distant_pos _ _) (indicator_nonneg (fun _ _ => w.nonneg _) _))

theorem border_mass (P : ℝ) (h : 0 < η) (s : η < 1) (e : 0 < ε)
    (w : Variation.Weight ε v) (j : (∫ x, distant z x) ≤ η) :
    Integrable (border z P η v) ∧ (∫ x, border z P η v x) ≤ price P * η := by
  obtain ⟨i,b⟩ := little_mass h s e w
  have u := Variation.outer_pos P
  have c : IntegrableOn (fun y : Space => v ‖y‖) (closedBall 0 (Variation.outer P)) :=
    ((w.cont e).comp continuous_norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have m : Integrable (Variation.cap P v) := (c.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball
  have v₀ : (∫ p, Variation.cap P v p) ≤
      surface * Variation.outer P + volume.real (ball (0:Space) (Variation.outer P)) := by
    unfold Variation.cap
    rw [integral_indicator measurableSet_ball]
    rcases w with rfl|rfl
    · exact (weight_mass e u.le).trans (le_add_of_nonneg_right measureReal_nonneg)
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg surface_nonneg u.le)
  have a := beta_integrable.mul_prod i
  have d := (distant_int z).mul_prod m
  refine ⟨a.add d,?_⟩
  unfold border price
  rw [Measure.volume_eq_prod, integral_add a d,integral_prod_mul,integral_prod_mul,add_mul _ _ η]
  exact add_le_add ((mul_le_mul_of_nonneg_left b
    (integral_nonneg fun x => (beta_pos x).le)).trans_eq (by ring))
    ((mul_le_mul j v₀ (integral_nonneg fun x =>
      indicator_nonneg (fun _ _ => w.nonneg _) x) h.le).trans_eq (mul_comm _ _))

theorem omitted (w : Variation.Weight ε v) (h : 0 < η) (k : 1/η ≤ z)
    (p : 1 ≤ P) (x : Y) (a : ‖x.2‖ ≤ P) :
    (1-ringCut z P (2*η) x)*Variation.base v x ≤ border z P η v x := by
  have i : 1-ringCut z P (2*η) x ≤ 1 := sub_le_self _ (unit_bound _ _ _ _).1
  by_cases g : ‖x.2‖ < 4*η
  · apply (mul_le_of_le_one_left (w.base_nonneg _) i).trans
    rw [border,little,indicator_of_mem (mem_ball_zero_iff.mpr g)]
    exact le_add_of_nonneg_right (mul_nonneg (distant_pos _ _)
      (indicator_nonneg (fun _ _ => w.nonneg _) _))
  by_cases l : |x.1| ≤ z
  · rw [Radial.unit (by exact lt_of_lt_of_le (by positivity) k) (by positivity)
      (by positivity) x l (by linarith) a, sub_self,zero_mul]
    exact border_pos w z P η x
  apply (mul_le_of_le_one_left (w.base_nonneg _) i).trans
  have b : x.2 ∈ ball (0:Space) (Variation.outer P) :=
    mem_ball_zero_iff.mpr (by unfold Variation.outer; linarith [le_abs_self P])
  rw [border,distant,indicator_of_mem (show x.1 ∈ {y | z ≤ |y|} from (lt_of_not_ge l).le),
    Variation.cap,indicator_of_mem b]
  exact le_add_of_nonneg_left (mul_nonneg (beta_pos _).le
    (indicator_nonneg (fun _ _ => w.nonneg _) _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
