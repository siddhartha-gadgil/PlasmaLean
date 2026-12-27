/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenFront

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

def Local (T : ℝ) (E : ℕ → ℝ → Space → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ t ∂times T, ∀ᵐ x,
    ‖x‖ ≤ R → E j t x ≤ ε

variable {T C B : ℝ} {a : ℕ → Field} {E : ℕ → ℝ → Space → ℝ}

theorem Local.tail (l : Local T E)
    (b : ∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᵐ t ∂times T, ∀ᵐ x, weight x * E j t x ≤ ε := by
  have lim : Tendsto (fun R : ℝ => exp (-R)*|B|) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const |B|)
  obtain ⟨R,r⟩ := (lim.eventually (gt_mem_nhds p)).exists
  filter_upwards [l R ε p] with j h
  filter_upwards [h,b j] with s m n
  filter_upwards [m,n] with x u v
  unfold weight
  by_cases d : ‖x‖ ≤ R
  · exact (mul_le_mul_of_nonneg_left (u d) (exp_pos _).le).trans
      (mul_le_of_le_one_left p.le (exp_le_one_iff.mpr (by simp)))
  exact (mul_le_mul_of_nonneg_left (v.trans (le_abs_self B)) (exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (not_le.mp d).le))
      (abs_nonneg _)).trans r.le)

theorem peak_limit (pt : 0 ≤ T) (pc : 0 ≤ C) (r : ∀ j, Retarded (a j) T C (E j))
    (l : Local T E) (b : ∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᵐ t ∂times T, (a j).peak t ≤ ε := by
  intro ε pe
  have p := div_pos pe (exp_pos (rate C T*T))
  filter_upwards [l.tail b p] with j h
  simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using (r j).growth pc pt p.le h

theorem smooth_limit (pt : 0 ≤ T) (pc : 0 ≤ C) (r : ∀ j, Retarded (a j) T C (E j))
    (l : Local T E) (b : ∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) (R ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᵐ t ∂times T, ∀ μ : Measure Space, Field.Kernel μ 0 R →
      (∫ y, (a j).f t y ∂μ) ≤ ε := by
  filter_upwards [peak_limit pt pc r l b _ (div_pos pe (exp_pos R))] with j h
  filter_upwards [h] with t m
  intro μ k
  have z := (a j).average k t
  rw [weight,norm_zero,neg_zero,exp_zero,one_mul] at z
  exact z.trans ((mul_le_mul_of_nonneg_left m (exp_pos _).le).trans_eq
    (mul_div_cancel₀ _ (exp_pos _).ne'))

theorem local_limit (pt : 0 ≤ T) (pc : 0 ≤ C) (r : ∀ j, Retarded (a j) T C (E j))
    (l : Local T E) (b : ∀ j, ∀ᵐ t ∂times T, ∀ᵐ x, E j t x ≤ B) :
    Local T (fun j => (a j).f) := by
  intro R ε pe
  filter_upwards [peak_limit pt pc r l b _ (mul_pos (exp_pos (-R)) pe)] with j h
  filter_upwards [h] with t m
  filter_upwards [(a j).peak_upper t] with x u
  intro hx
  exact le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg hx)) ((a j).nonneg t x)).trans u).trans m) (exp_pos _)

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
