/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialQuarter

/-! # Detecting the cold layer by a scalar cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- A cubic cutoff with derivative bounded by 96 times the gas fraction. -/
def weight (s : ℝ) := 96*s*max (1-4*s) 0

def detect (s : ℝ) := ∫ t in (0:ℝ)..s, weight t

theorem weight_cont : Continuous weight := by unfold weight; fun_prop

theorem detect_deriv (s : ℝ) : HasDerivAt detect (weight s) s :=
  intervalIntegral.integral_hasDerivAt_right (weight_cont.intervalIntegrable _ _)
    weight_cont.stronglyMeasurable.stronglyMeasurableAtFilter weight_cont.continuousAt

theorem detect_regular : ContDiff ℝ 1 detect := by
  rw [contDiff_one_iff_deriv,show deriv detect = weight from funext fun s =>
    (detect_deriv s).deriv]
  exact ⟨fun s => (detect_deriv s).differentiableAt,weight_cont⟩

theorem detect_zero : detect 0 = 0 := by simp [detect]

theorem detect_nonneg {s : ℝ} (p : 0 ≤ s) : 0 ≤ detect s := by
  apply intervalIntegral.integral_nonneg p
  intro z hz
  exact mul_nonneg (mul_nonneg (by norm_num) hz.1) (le_max_right ..)

theorem detect_end : detect (1/4) = 1 := by
  have h (t : ℝ) (m : t ∈ Set.uIcc (0:ℝ) (1/4)) :
      HasDerivAt (fun s : ℝ => 48*s^2-128*s^3) (weight t) t := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)] at m
    rw [weight,max_eq_left (by linarith [m.2] : 0 ≤ 1-4*t)]
    convert (((hasDerivAt_id' t).pow 2).const_mul 48).sub
      (((hasDerivAt_id' t).pow 3).const_mul 128) using 1
    ring
  rw [detect,intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (weight_cont.intervalIntegrable _ _)]
  norm_num

theorem detect_top {s : ℝ} (p : 1/4 ≤ s) : detect s = 1 := by
  have h : (∫ t in (1/4:ℝ)..s, weight t) = 0 := by
    rw [intervalIntegral.integral_of_le p]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [weight,max_eq_right (by linarith [ht.1] : 1 - 4*t ≤ 0)]
  rw [detect,← intervalIntegral.integral_add_adjacent_intervals
    (weight_cont.intervalIntegrable 0 (1/4)) (weight_cont.intervalIntegrable _ s),h,add_zero]
  exact detect_end

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
