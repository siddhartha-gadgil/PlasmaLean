/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyOperator
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Differentiating a locally normally convergent Cauchy series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Metric

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem sum_derivative {F : ℕ → U → V} {x : U} {R : ℝ} {u : ℕ → ℝ}
    (pr : 0 < R) (su : Summable u) (an : ∀ n, AnalyticOnNhd ℂ (F n) (ball x R))
    (bd : ∀ n, ∀ y ∈ ball x R, ‖F n y‖ ≤ u n) {y : U} (hy : y ∈ ball x (R/2)) :
    Summable (fun n => fderiv ℂ (F n) y) ∧
    HasFDerivAt (fun z => ∑' n, F n z) (∑' n, fderiv ℂ (F n) y) y := by
  have sd : Summable (fun n => 2*u n/(R/2)) := (su.mul_left 2).div_const _
  have d (n : ℕ) (z : U) (hz : z ∈ ball x (R/2)) :
      ‖fderiv ℂ (F n) z‖ ≤ 2*u n/(R/2) :=
    ball_derivative (half_pos pr) (an n) (bd n) (by rwa [sub_half])
  refine ⟨sd.of_norm_bounded (fun n => d n y hy),?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected (f := F) (f' := fun n => fderiv ℂ (F n))
    sd isOpen_ball (convex_ball x (R/2)).isPreconnected
    (fun n z hz => (an n z (ball_subset_ball (half_le_self pr.le) hz)).differentiableAt.hasFDerivAt)
    d (mem_ball_self (half_pos pr)) (su.of_norm_bounded (fun n => bd n x (mem_ball_self pr))) hy

end PlasmaLean.Circular.Construction.Flow.Cauchy
