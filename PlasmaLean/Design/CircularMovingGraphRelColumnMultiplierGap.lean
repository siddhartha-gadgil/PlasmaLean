/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierSplit
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateSmooth

/-! # Full-line drift increments including the two moving jumps -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

open Translate

theorem transport_gap (i : Fin 6) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ η : ℝ, η ≤ 1 → ∀ x : Y × Y,
      ‖x.1.2‖ ≤ R → ‖x.2-x.1‖ ≤ η →
      ‖speciesFlow r i t x.2 - speciesFlow r i t x.1‖ ≤
        C * (η + strip η (t,x.1.1)) := by
  obtain ⟨B,b,f⟩ := remainder_uniform r i R
  obtain ⟨_,_,m⟩ := r.step
  let A := 2 * (‖charges e i‖ * (D+D))
  refine ⟨max B A,le_max_of_le_left b,fun t ht η l x a u => ?_⟩
  have n := u.trans l
  rw [norm_sub_rev] at n u
  have k := f (t,x.1) ht a (x.1-x.2) n
  have j := jump_bound m r.bd e i (t,x.1) (x.1-x.2) ((norm_fst_le _).trans u)
  have q := norm_add_le (remainder r i (t,x.1) (x.1-x.2)) ((0:ℝ),jump e H i (t,x.1) (x.1-x.2))
  have g : ‖((0:ℝ),jump e H i (t,x.1) (x.1-x.2))‖ ≤ A * strip η (t,x.1.1) := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact j
  have d := q.trans (add_le_add (k.trans (mul_le_mul_of_nonneg_left u b)) g)
  rw [Translate.remainder,sub_add_cancel,Translate.shift] at d
  simp only [sub_sub_cancel] at d
  rw [norm_sub_rev,mul_add]
  exact d.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg _).trans u))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (strip_nonneg _ _)))

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
