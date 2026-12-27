/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimBorder

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε z L P M : ℝ} {F : Y → ℝ} {v : ℝ → ℝ}

def missing (z P η : ℝ) (v : ℝ → ℝ) (F : Y → ℝ) (x : Y × Y) :=
  (1-ringCut z P (2*η) x.1) * Variation.pair η v F (rectangle η η) x

theorem terminal_bound (f : Variation.Slot L M F) (p : 1 ≤ P) (wide : L+1 ≤ P)
    (h : 0 < η) (s : η < 1) (e : 0 < ε) (w : Variation.Weight ε v)
    (k : 1/η ≤ z) (j : (∫ x, distant z x) ≤ η) :
    Integrable (missing z P η v F) ∧ (∫ x, missing z P η v F x) ≤ price P * (M+M) := by
  obtain ⟨u,o⟩ := border_mass P h s e w j
  obtain ⟨m,b⟩ := lift h (u.mul_const ((M+M)/η))
  have n := f.nonneg
  have y : ∀ x : Y × Y, missing z P η v F x ≤
      border z P η v x.1 * ((M+M)/η) * rectangle η η (x.2-x.1) := by
    intro x
    have r := rectangle_nonneg h h (x.2-x.1)
    have g := border_pos w z P η x.1
    by_cases a : ‖x.2-x.1‖ ≤ η
    · by_cases l : ‖x.1.2‖ ≤ P
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (mul_le_mul (omitted w h k p _ l) (jump f h x) (abs_nonneg _) g) r)
        unfold missing Variation.pair
        exact le_of_eq (by ring)
      rw [missing,Variation.pair,jump_zero f s wide a (lt_of_not_ge l).le,abs_zero,
        mul_zero,mul_zero]
      positivity
    simp [missing,Variation.pair,(Variation.kernel_rectangle h).off _ (lt_of_not_ge a)]
  have r : Measurable (missing z P η v F) := by
    have q := (annulus (lt_of_lt_of_le (by positivity) k) (zero_lt_one.trans_le p)
      (by positivity : 0 < 2*η)).smooth.continuous.measurable
    exact (measurable_const.sub (q.comp measurable_fst)).mul
      (Variation.pair_meas η f.meas (w.base_cont e).measurable (Variation.kernel_rectangle h).meas)
  have a := m.mono' r.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ missing z P η v F x from
      mul_nonneg (sub_nonneg.mpr (unit_bound _ _ _ _).2)
        (Variation.pair_nonneg w (Variation.kernel_rectangle h) F x))]
    exact y x)
  refine ⟨a,(integral_mono a m y).trans ?_⟩
  rw [b,integral_mul_const]
  exact (mul_le_mul_of_nonneg_right o (by positivity : 0 ≤ (M+M)/η)).trans_eq (by field_simp)

variable {T e D Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- One normal length controls the omitted entropy at every time, simultaneously for all slots. -/
theorem terminal {P₀ : ℝ} (p : 1 ≤ P₀) (wide : L+1 ≤ P₀)
    (pe : 0 < ε) (le : ε ≤ 1) (h : 0 < η) (s : η ≤ ε^2/2) :
    ∃ z : ℝ, 1/η ≤ z ∧ (∫ x, distant z x) ≤ η ∧
      ∀ v, Variation.Weight ε v → ∀ i t,
      let H := missing z P₀ η v (speciesPhase r i t)
      Integrable H ∧ (∫ x, H x) ≤ price P₀ * (r.C+r.C) := by
  obtain ⟨z,k,j⟩ := remote h
  exact ⟨z,k,j,fun _ w i t => terminal_bound (Variation.species_slot r i t) p wide
    h (by nlinarith) pe w k j⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
