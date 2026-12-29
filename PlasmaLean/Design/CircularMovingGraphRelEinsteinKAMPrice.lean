/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMSolve

/-! # Lower price of an inverse-frequency launch -/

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

namespace Hue

theorem amount_floor {m M : ℝ} (a : 0 < m) (b : m ≤ M) :
    1.98e-13 * M ≤ amount (lowEdge m) (highEdge M) := by
  have n := a.trans_le b
  have q := gyro_pos
  have j := doppler_pos
  have u := sqrt_pos.mpr n
  have y : 43e9 * √M ≤ highEdge M := by
    rw [highEdge,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ u.le
    exact (by norm_num : (43e9:ℝ) ≤ 27.9e9*1.57).trans
      (mul_le_mul gyro_range.1 doppler_range.1 (by norm_num) q.le)
  have r : lowEdge m ≤ 18e9 * √M := by
    rw [lowEdge,div_le_iff₀ j,mul_right_comm (18e9:ℝ)]
    exact mul_le_mul (by linarith only [doppler_range.1,gyro_range.2])
      (sqrt_le_sqrt b) (sqrt_nonneg _) (by positivity)
  have g := (edges a b).1
  have v : 0 ≤ (43e9 * √M)^2 - (18e9 * √M)^2 := sub_nonneg.mpr (by gcongr; norm_num)
  have l := light_pos
  unfold amount
  refine le_trans (b := 4*3.14*27.9e9/(SI.light^3*10^20) *
    ((43e9 * √M)^2 - (18e9 * √M)^2)) ?_ ?_
  · rw [mul_pow,mul_pow,← sub_mul,← mul_assoc,sq_sqrt n.le,SI.light]
    exact mul_le_mul_of_nonneg_right (by norm_num) n.le
  apply mul_le_mul _ _ v (by positivity)
  · have t := pi_gt_d2.le
    have i := gyro_range.1
    gcongr
  exact sub_le_sub (pow_le_pow_left₀ (by positivity) y _) (pow_le_pow_left₀ g.le r _)

theorem costly {m M b : ℝ} (a : 0 < m) (u : m ≤ M) (l : 3.9e17 ≤ b)
    (e : b^2 ≤ M) (c : Control) :
    1.7e41 < amount (lowEdge m) (highEdge M) * b * localTemp c 0 := by
  have g : 1.98e-13 * (3.9e17)^2 ≤ amount (lowEdge m) (highEdge M) :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) l 2).trans e)
      (by norm_num)).trans (amount_floor a u)
  have q := (initial_temp c).1.le
  refine lt_of_lt_of_le (b:=1.98e-13*(3.9e17:ℝ)^2*3.9e17*15) (by norm_num) ?_
  gcongr

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
