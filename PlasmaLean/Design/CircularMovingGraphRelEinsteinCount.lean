/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLines

/-! # Counting the common modes in the fundamental band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

variable {m M : ℝ}

/-- The selected frequency interval fills a number of modes per
electron comparable to the cube of the maximum field strength.
The constants are for B in tesla. -/
theorem count_bounds (a : 0 < m) (b : m ≤ M) :
    modes (lowEdge m) (highEdge M) ∈
      Icc (2.28e-13 * (√M)^3) (2.85e-13 * (√M)^3) := by
  have n := a.trans_le b
  have q := gyro_pos
  have j := doppler_pos
  have u := sqrt_pos.mpr n
  have y : 43e9 * √M ≤ highEdge M := by
    rw [highEdge,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ u.le
    exact (by norm_num : (43e9:ℝ) ≤ 27.9e9*1.57).trans
      (mul_le_mul gyro_range.1 doppler_range.1 (by norm_num) q.le)
  have z : highEdge M ≤ 45e9 * √M := by
    rw [highEdge,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ u.le
    exact (mul_le_mul gyro_range.2 doppler_range.2 j.le (by norm_num)).trans (by norm_num)
  have r : lowEdge m ≤ 18e9 * √M := by
    rw [lowEdge,div_le_iff₀ j,mul_right_comm (18e9:ℝ)]
    exact mul_le_mul (by linarith only [doppler_range.1,gyro_range.2])
      (sqrt_le_sqrt b) (sqrt_nonneg _) (by positivity)
  have g := (edges a b).1
  have v : 0 ≤ (43e9 * √M)^3 - (18e9 * √M)^3 := sub_nonneg.mpr (by gcongr; norm_num)
  have l := light_pos
  unfold modes
  constructor
  · refine le_trans (b := 8*3.14/(3*SI.light^3*10^20) *
      ((43e9 * √M)^3 - (18e9 * √M)^3)) ?_ ?_
    · rw [mul_pow,mul_pow,← sub_mul,← mul_assoc,SI.light]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    apply mul_le_mul _ _ v (by positivity)
    · have t := pi_gt_d2.le
      gcongr
    exact sub_le_sub (pow_le_pow_left₀ (by positivity) y _) (pow_le_pow_left₀ g.le r _)
  refine le_trans (b := 8*3.15/(3*SI.light^3*10^20) * (45e9*√M)^3) ?_ ?_
  · have t := pi_lt_d2.le
    apply mul_le_mul_of_nonneg _ _ (by positivity) (by positivity)
    · gcongr
    exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (g.trans (edges a b).2).le z _)
  rw [mul_pow,← mul_assoc,SI.light]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem affordable (a : 0 < m) (b : m ≤ M) (cap : M ≤ 140^2) :
    6.02*M*modes (lowEdge m) (highEdge M) ≤ 0.1 := by
  have g := (edges a b)
  have v := modes_pos g.1.le g.2
  have l : √M ≤ 140 := sqrt_le_iff.mpr ⟨by norm_num,cap⟩
  refine le_trans (b := 6.02*140^2*(2.85e-13*140^3)) ?_ (by norm_num)
  exact mul_le_mul (by gcongr) ((count_bounds a b).2.trans (by gcongr)) v.le (by norm_num)

theorem many (a : 0 < m) (b : m ≤ M) (high : 4000^2 ≤ M) :
    0.014 ≤ modes (lowEdge m) (highEdge M) := by
  have r : 4000 ≤ √M := le_sqrt_of_sq_le high
  exact le_trans (b := 2.28e-13*4000^3) (by norm_num)
    (le_trans (by gcongr) (count_bounds a b).1)

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
