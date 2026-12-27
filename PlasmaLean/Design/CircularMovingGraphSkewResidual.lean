/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewFlow
public import PlasmaLean.Design.CircularMovingGraphSkewResolvent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform convergence of the regularization residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
open Set Filter Topology
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0)
include sk

/-- The residual map is contractive even as the resolvent norm grows. -/
theorem residual_norm (A : X →L[ℝ] X) {ε : ℝ} (p : 0 < ε)
    (eq : ∀ x, K (A x) - ε • A x = x) (x : X) : ‖ε • A x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
  have h := abs_real_inner_le_norm x (A x)
  rw [resolvent_inner K sk A eq,abs_mul,abs_neg,abs_of_pos p,
    abs_of_nonneg (sq_nonneg _),pow_two,← mul_assoc] at h
  rcases (norm_nonneg (A x)).eq_or_lt with z|a
  · rw [← z,mul_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right h a

variable [CompleteSpace X]

/-- First approximate the initial state by a vector in the range of K,
then take the regularization scale to zero on a fixed time interval. -/
theorem residual_uniform (inj : Function.Injective K)
    (ε : ℕ → ℝ) (p : ∀ n, 0 < ε n) (lim : Tendsto ε atTop (𝓝 0))
    (A : ℕ → X →L[ℝ] X) (eq : ∀ n x, K (A n x) - ε n • A n x = x)
    (initial : ∀ n x, ‖A n (K x)‖ ≤ ‖x‖)
    (B : X →L[ℝ] X) (x : X) (T : ℝ) (_pt : 0 < T) :
    TendstoUniformlyOn (fun n t => ε n • A n (path (A n) B x t))
      (fun _ => 0) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ pd
  let C := Real.exp (‖B‖*T)
  have cp : 0 < C := Real.exp_pos _
  obtain ⟨y,hy⟩ := (dense_range K sk inj).exists_dist_lt x (div_pos (half_pos pd) cp)
  rw [dist_eq_norm,lt_div_iff₀ cp,mul_comm] at hy
  let R := ‖y‖ + 2*‖B‖*‖K y‖
  have small : ∀ᶠ n in atTop, ε n * (C*R) < δ/2 :=
    (lim.mul_const (C*R)).eventually (gt_mem_nhds (by rw [zero_mul]; exact half_pos pd))
  filter_upwards [small] with n hn
  intro t ht
  have cap : Real.exp (‖B‖*t) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _))
  have reg : ‖ε n • A n (path (A n) B (K y) t)‖ < δ/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p n)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (p n).le) hn
    exact (path_regular_bound K sk (A n) B (p n) (eq n) (initial n) y ht.1).trans
      (mul_le_mul_of_nonneg_right cap (by positivity))
  rw [dist_zero_left]
  refine (norm_le_insert' _ (ε n • A n (path (A n) B (K y) t))).trans_lt ?_
  rw [← smul_sub,← map_sub]
  have rest := (residual_norm K sk (A n) (p n) (eq n) _).trans
    (path_sub_bound K sk (A n) B (p n) (eq n) x (K y) ht.1)
  exact (add_lt_add reg (rest.trans_lt ((mul_le_mul_of_nonneg_right cap
    (norm_nonneg _)).trans_lt hy))).trans_eq (add_halves δ)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
