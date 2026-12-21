/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySolve

/-! # Finite order regularity of the convergent Cauchy series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Metric

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem sum_smooth {F : ℕ → U → V} {x : U} {R : ℝ} {u : ℕ → ℝ}
    (pr : 0 < R) (su : Summable u) (an : ∀ n, AnalyticOnNhd ℂ (F n) (ball x R))
    (bd : ∀ n, ∀ y ∈ ball x R, ‖F n y‖ ≤ u n) (k : ℕ) :
    ContDiffOn ℂ k (fun z => ∑' n, F n z) (ball x (R/2^(k+1))) := by
  induction k generalizing V R u with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro y hy
    exact (sum_derivative pr su an bd (by simpa using hy : y ∈ ball x (R/2))).2.continuousAt.continuousWithinAt
  | succ k ih =>
    have sub : ball x (R/2^(k+1+1)) ⊆ ball x (R/2) := by
      apply ball_subset_ball
      exact div_le_div_of_nonneg_left pr.le (by norm_num)
        (le_self_pow₀ (by norm_num) (by omega))
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy => (sum_derivative pr su an bd (sub hy)).2.differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have h := ih (F := fun n => fderiv ℂ (F n)) (half_pos pr) ((su.mul_left 2).div_const (R/2))
      (fun n z hz => (an n z (ball_subset_ball (half_le_self pr.le) hz)).fderiv)
      (fun n z hz => ball_derivative (half_pos pr) (an n) (bd n) (by rwa [sub_half]))
    rw [div_div,← pow_succ'] at h
    exact h.congr (fun y hy => (sum_derivative pr su an bd (sub hy)).2.fderiv)

variable {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U} {r M : ℝ}

theorem Data.smooth (h : Data A f x r M) :
    ContDiffOn ℂ 2 (solution A f) (ball (x,0) (radius r M / 8)) := by
  have inside (z : U × ℂ) (hz : z ∈ ball (x,0) (radius r M)) : z.1 ∈ ball x (2*r) :=
    ball_subset_ball (by linarith [h.rad]) (h.inside hz).1
  have su := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right M
  have d := sum_smooth (F := term A f) h.positive su
    (fun n z hz => term_analytic (h.coeff _ (inside z hz)) (h.init _ (inside z hz)) n) h.major 2
  norm_num at d
  exact d

end PlasmaLean.Circular.Construction.Flow.Cauchy
