/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrability of the reciprocal root gap on the entire mirror bracket

A simple root gives a nonvanishing divided difference. The remaining
singularity is exactly the integrable distance power −1/2.
-/

@[expose] public section
namespace PlasmaLean.Circular
open Real Set MeasureTheory
open scoped Interval

private theorem gap_power {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    IntervalIntegrable (fun t : ℝ => |t-θ| ^ (-(1/2:ℝ))) volume 0 π := by
  apply IntervalIntegrable.trans (b := θ)
  · have hp := (intervalIntegral.intervalIntegrable_rpow' (a := θ) (b := 0)
      (r := -(1/2:ℝ)) (by norm_num)).comp_sub_left θ
    simp only [sub_self, sub_zero] at hp
    apply hp.congr_uIoo
    intro t h
    rw [uIoo_of_le ht.1.le] at h
    simp [abs_of_neg (sub_neg.mpr h.2)]
  · have hp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π-θ)
      (r := -(1/2:ℝ)) (by norm_num)).comp_sub_right θ
    simp only [zero_add, sub_add_cancel] at hp
    apply hp.congr_uIoo
    intro t h
    rw [uIoo_of_le ht.2.le] at h
    simp [abs_of_pos (sub_pos.mpr h.1)]

/-- Both the allowed and forbidden sides of each regular mirror have finite
reciprocal square-root gap integral, with no exclusion of either endpoint. -/
theorem mirror_gap {θ : ℝ} (ht : θ ∈ Ioo 0 π) :
    IntegrableOn (fun t => 1 / Real.sqrt |(2 - Real.cos θ) - (2 - Real.cos t)|)
      (Icc (-Real.pi) Real.pi) := by
  have hn (t : ℝ) (h : t ∈ Icc 0 π) : dslope cos θ t ≠ 0 := by
    by_cases he : t = θ
    · rw [he, dslope_same, (hasDerivAt_cos θ).deriv]
      exact neg_ne_zero.mpr (sin_pos_of_mem_Ioo ht).ne'
    intro hz
    have heq := sub_smul_dslope cos θ t
    rw [hz, smul_zero] at heq
    exact he (strictAntiOn_cos.injOn h (Ioo_subset_Icc_self ht) (sub_eq_zero.mp heq.symm))
  have hc : ContinuousOn (dslope cos θ) (Icc 0 π) := by
    intro t h
    by_cases he : t = θ
    · subst t
      exact (continuousAt_dslope_same.mpr (hasDerivAt_cos θ).differentiableAt).continuousWithinAt
    exact (continuousWithinAt_dslope_of_ne he).mpr continuous_cos.continuousWithinAt
  have hf : ContinuousOn (fun t => 1 / √|dslope cos θ t|) [[0,π]] := by
    rw [uIcc_of_le pi_pos.le]
    exact continuousOn_const.div (continuous_sqrt.comp_continuousOn hc.abs)
      fun t h => (sqrt_pos.mpr (abs_pos.mpr (hn t h))).ne'
  let f := fun t => 1 / √|(2-cos θ) - (2-cos t)|
  have hpos : IntervalIntegrable f volume 0 π := by
    apply ((gap_power ht).continuousOn_mul hf).congr_uIoo
    intro t _
    change 1 / √|dslope cos θ t| * |t-θ| ^ (-(1/2:ℝ)) = 1 / √|(2-cos θ)-(2-cos t)|
    rw [Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow,
      show (2-cos θ)-(2-cos t) = cos t - cos θ by ring,
      ← sub_smul_dslope cos θ t, smul_eq_mul, abs_mul, Real.sqrt_mul (abs_nonneg _)]
    ring
  have hneg : IntervalIntegrable f volume (-π) 0 := by
    simpa [f] using hpos.symm.comp_sub_left 0
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
    (show -π ≤ π by linarith [pi_pos])]
  exact hneg.trans hpos

end PlasmaLean.Circular
