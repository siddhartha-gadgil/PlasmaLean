/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnTemperature
public import PlasmaLean.Design.CircularMovingGraphBurnLedgerInventory

/-! # From the lower reaction rate to a strictly positive gain margin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set
open Bath.Burn

theorem survival_floor {z : ℝ} (h : z ≤ 0.845) : 0.42 < Real.exp (-z) := by
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr (neg_le_neg h))
  rw [Real.exp_neg,lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  apply (Real.exp_bound' (x := 0.845) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans_lt
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem rate_floor {t : ℝ} (ht : t ≤ 10) : 0.0029 < 0.005715 * Real.exp (-0.067*t) := by
  have h : Real.exp (-0.67) ≤ Real.exp (-0.067*t) :=
    Real.exp_le_exp.mpr (by linarith)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
  have a := Real.exp_bound' (x := 0.67) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at a
  linarith

private theorem integral_lower {S : ℝ} (h : 9.75 ≤ S) :
    0.04091 < 0.005715 / 0.067 * (1 - Real.exp (-0.067*S)) := by
  have a := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.65325) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have e : Real.exp (-0.067*S) ≤ Real.exp (-0.65325) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at e
  rw [← one_div] at e
  have z := (le_div_iff₀ (Real.exp_pos _)).mp e
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (-0.067*S)).le
  norm_num at z b ⊢
  linarith only [z,b]

/-- Integrate the estimated survival rate on the actual trajectory. -/
theorem burn_count {x : ℝ → State} {S : ℝ} (p : Pulse x S) (h : 9.75 ≤ S)
    (earns : ∀ t ∈ Icc 0 S, 0.005715 * Real.exp (-0.067*t) ≤ (x t).R) :
    0.04091 < (x S).b := by
  let B := fun t : ℝ => 0.005715 / 0.067 * (1 - Real.exp (-0.067*t))
  have d (t : ℝ) : HasDerivAt B (0.005715 * Real.exp (-0.067*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul (-0.067)).exp.const_sub 1).const_mul
      (0.005715 / 0.067)) using 1
    ring
  have ie : IntervalIntegrable (fun t : ℝ => 0.005715 * Real.exp (-0.067*t)) volume 0 S :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have l := intervalIntegral.integral_mono_on p.duration.1 ie p.burn earns
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (p.rates t (by rwa [uIcc_of_le p.duration.1] at ht)).burn) p.burn
  rw [r,p.initial.1,sub_zero,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) ie,show B 0 = 0 by simp [B],sub_zero] at l
  exact (integral_lower h).trans_le l

theorem rate_gains {x : ℝ → State} {S : ℝ} (p : Source x S) (h : 9.75 ≤ S)
    (earns : ∀ t ∈ Icc 0 S, 0.005715 * Real.exp (-0.067*t) ≤ (x t).R) :
    13.08 < fusion x S / input x S ∧ 2.33 < netDeposit x S / input x S :=
  p.pulse.gains (burn_count p.pulse h earns)

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
