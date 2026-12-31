/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Schedule

/-! # Propagation of the correction budget -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

namespace Course
variable (d : Course)

theorem allowed (n : ℕ) :
    errors d.e n ≤ allowance d.η (d.ρ/2) (2*d.K) * (shrink d.s n)^12 := by
  have h := d.small.trans (min_le_left _ _)
  have s := pow_le_pow_of_le_one (stride_pos n).le (stride_le n) (show 12 ≤ 26 by norm_num)
  unfold errors shrink
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul h s (pow_nonneg (stride_pos n).le _) (d.nonneg.trans h)

theorem cost_bound (n : ℕ) :
    price d.η d.ρ d.K * errors d.e n / (shrink d.s n)^12 ≤ d.cost n := by
  have h := pow_le_pow_of_le_one (stride_pos n).le (stride_le n) (show 1 ≤ 14 by norm_num)
  rw [pow_one] at h
  have p := stride_pos n
  have a := d.stripSize.1
  calc
    _ = factor d.η d.ρ d.K d.s * d.e * stride n ^ 14 := by
      unfold factor errors shrink
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h
      (mul_nonneg (factor_pos _ _ _ a).le d.nonneg)

theorem error_bound (n : ℕ) :
    price d.η d.ρ d.K * (errors d.e n)^2 / (shrink d.s n)^24 ≤ errors d.e (n+1) := by
  have h : price d.η d.ρ d.K * d.e / (d.s/16)^24 ≤ (1/2)^26 := by
    have a := d.small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have b := (le_div_iff₀ (price_pos d.η d.ρ d.K)).mp a
    exact (div_le_iff₀ (pow_pos (div_pos d.stripSize.1 (by norm_num)) 24)).mpr (by
      rw [mul_comm (price _ _ _),mul_comm ((1/2:ℝ)^26)]
      exact b)
  have p := stride_pos n
  have a := d.stripSize.1
  have r := pow_le_pow_of_le_one p.le (stride_le n) (show 26 ≤ 28 by norm_num)
  calc
    _ = d.e * (price d.η d.ρ d.K * d.e / (d.s/16)^24) * stride n ^ 28 := by
      unfold errors shrink
      field_simp
    _ ≤ d.e * ((1/2)^26) * stride n ^ 26 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h d.nonneg) r (pow_nonneg p.le _)
        (mul_nonneg d.nonneg (by positivity))
    _ = _ := by
      unfold errors
      rw [stride_next,mul_pow]
      ring

end Course

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
