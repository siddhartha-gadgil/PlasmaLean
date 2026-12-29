/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInversePitch

/-! # Vacuum stock of a common inverse-frequency brightness profile -/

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

/-- Brightness in keV, proportional to inverse frequency on a fixed
positive band. The resulting specific intensity is linear in ν.
This is a prescribed shape for a single grey group. -/
def shade (L H A : ℝ) := (Ioc L H).indicator (fun ν => A * (gyroHz / ν))

def amount (L H : ℝ) := (4*π*gyroHz / (SI.light^3 * 10^20)) * (H^2-L^2)

variable {L H m M : ℝ}

theorem amount_pos (n : 0 ≤ L) (p : L < H) : 0 < amount L H := by
  have v : 0 < H^2-L^2 := sub_pos.mpr (by gcongr)
  have j := light_pos
  have g := gyro_pos
  unfold amount
  positivity

theorem shade_stock (n : 0 ≤ L) (p : L ≤ H) (A : ℝ) :
    stock (shade L H A) = amount L H * A := by
  have f (ν : ℝ) : modeDensity ν * shade L H A ν =
      (Ioc L H).indicator (fun s => (8*π*gyroHz/(SI.light^3 * 10^20)*A) * s) ν := by
    by_cases h : ν ∈ Ioc L H
    · rw [shade,indicator_of_mem h,indicator_of_mem h,modeDensity]
      have z : 0 < ν := n.trans_lt h.1
      field_simp
    simp [shade,h]
  unfold stock amount
  simp_rw [f]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le p,
    intervalIntegral.integral_const_mul,integral_id]
  ring

theorem amount_bound (a : 0 < m) (b : m ≤ M) :
    amount (lowEdge m) (highEdge M) ≤ 2.63e-13 * M := by
  have n := a.trans_le b
  have q := gyro_pos
  have j := doppler_pos
  have z : highEdge M ≤ 44.68e9 * √M := by
    rw [highEdge,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact (mul_le_mul gyro_range.2 doppler_range.2 j.le (by norm_num)).trans (by norm_num)
  have g := (edges a b).1
  have l := light_pos
  unfold amount
  refine le_trans (b := 4*3.15*28.1e9/(SI.light^3*10^20) * (44.68e9*√M)^2) ?_ ?_
  · have t := pi_lt_d2.le
    have u := gyro_range.2
    apply mul_le_mul_of_nonneg _ _ (by positivity) (by positivity)
    · gcongr
    exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (g.trans (edges a b).2).le z _)
  rw [mul_pow,sq_sqrt n.le,← mul_assoc,SI.light]
  exact mul_le_mul_of_nonneg_right (by norm_num) n.le

theorem affordable (a : 0 < m) (b : m ≤ M) (cap : M ≤ 5300^2) :
    amount (lowEdge m) (highEdge M) * √M ≤ 0.04 := by
  have y : √M ≤ 5300 := sqrt_le_iff.mpr ⟨by norm_num,cap⟩
  have n := a.trans_le b
  refine le_trans (b := 2.63e-13*(5300:ℝ)^2*5300) ?_ (by norm_num)
  exact mul_le_mul ((amount_bound a b).trans (by gcongr)) y
    (sqrt_nonneg _) (by norm_num)

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
