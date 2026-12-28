/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingMaximum

/-! # Polynomial smoothing with an explicit second derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


namespace Cap
open Polynomial

/-- The central binomial ratio. -/
def error : ℕ → ℝ
  | 0 => 1
  | n+1 => error n * ((2*(n:ℝ)+1)/(2*(n+1)))

theorem error_pos (n : ℕ) : 0 < error n := by
  induction n with
  | zero => simp [error]
  | succ n h => rw [error]; positivity

theorem error_sq (n : ℕ) : (error n)^2 ≤ 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => simp [error]
  | succ n h =>
    rw [error,mul_pow,Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    field_simp
    nlinarith

theorem error_small {ε : ℝ} (h : 0 < ε) : ∃ n, error n ≤ ε := by
  obtain ⟨n,q⟩ := exists_nat_gt (1 / ε^2)
  refine ⟨n,?_⟩
  have w : 1 / ((n:ℝ)+1) ≤ ε^2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (by linarith : 1 / ε^2 ≤ (n:ℝ)+1)
  nlinarith [(error_sq n).trans w]

/-- Truncation of the binomial expansion of |t| in powers of 1 − t². -/
def smooth : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => smooth n - C (error n / (2*((n:ℝ)+1))) * (1-X^2)^(n+1)

theorem value_step (n : ℕ) (t : ℝ) :
    (smooth (n+1)).eval t = (smooth n).eval t -
      error n / (2*((n:ℝ)+1)) * (1-t^2)^(n+1) := by
  simp [smooth]

theorem slope_step (n : ℕ) (t : ℝ) :
    (derivative (smooth (n+1))).eval t = (derivative (smooth n)).eval t +
      error n * t * (1-t^2)^n := by
  simp [smooth,derivative_mul,derivative_pow]
  field_simp

theorem curvature (n : ℕ) (t : ℝ) :
    (derivative (derivative (smooth (n+1)))).eval t =
      (2*(n:ℝ)+1) * error n * (1-t^2)^n := by
  induction n with
  | zero => norm_num [smooth,derivative_mul,derivative_pow,error]
  | succ n ih =>
    have h := (((hasDerivAt_id' t).const_mul (error (n+1))).mul
      (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).pow (n+1)))
    have k := ((derivative (smooth (n+1))).hasDerivAt t).add h
    have e : (fun s => (derivative (smooth (n+2))).eval s) =
        (fun s => (derivative (smooth (n+1))).eval s + error (n+1) * s * (1-s^2)^(n+1)) :=
      funext (slope_step (n+1))
    change HasDerivAt (fun s => (derivative (smooth (n+1))).eval s + error (n+1) * s * (1-s^2)^(n+1)) _ t at k
    rw [← Polynomial.deriv,e,k.deriv,ih,error]
    simp only [Nat.cast_succ,Nat.add_sub_cancel,Pi.pow_apply,Pi.sub_apply,pow_succ (1-t^2) n]
    field_simp
    ring

end Cap

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
