/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatCost

/-! # A twice differentiable extension of the diffusion time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


/-- At and beyond the measurement time we keep only the terminal width.
This permits classical two-sided testing at the observation endpoint. -/
def cubic (s : ℝ) := (max s 0)^3

theorem cubic_nonneg (s : ℝ) : 0 ≤ cubic s := by unfold cubic; positivity

theorem cubic_eq (h : 0 ≤ s) : cubic s = s^3 := by rw [cubic,max_eq_left h]

theorem cubic_deriv (s : ℝ) :
    HasDerivAt cubic (3*(max s 0)^2) s := by
  rcases lt_trichotomy s 0 with l|rfl|l
  · rw [max_eq_right l.le,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    simp [cubic,max_eq_right (le_of_lt hy)]
  · norm_num
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply squeeze_zero_norm' (a:=fun t : ℝ => (max t 0)^2)
    · filter_upwards with t
      simp only [cubic,zero_add,max_self,zero_pow (by norm_num : 3 ≠ 0),sub_zero,smul_eq_mul]
      rcases le_or_gt t 0 with a|a
      · simp [max_eq_right a]
      rw [max_eq_left a.le,pow_succ,←mul_assoc,mul_comm t⁻¹,mul_assoc,
        inv_mul_cancel₀ a.ne',mul_one,Real.norm_of_nonneg (sq_nonneg _)]
    have c : Continuous (fun t : ℝ => (max t 0)^2) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [max_eq_left l.le]
  have a : HasDerivAt (fun y : ℝ => y^3) (3*s^2) s := by
    simpa using (hasDerivAt_id' s).fun_pow 3
  apply a.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds l] with y hy using cubic_eq (le_of_lt hy)

private theorem pos_square (s : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2*max s 0) s := by
  rcases lt_trichotomy s 0 with l|rfl|l
  · rw [max_eq_right l.le,mul_zero]
    apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds l] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · norm_num
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply squeeze_zero_norm' (a:=fun t : ℝ => max t 0)
    · filter_upwards with t
      simp only [zero_add,max_self,zero_pow (by norm_num : 2 ≠ 0),sub_zero,smul_eq_mul]
      rcases le_or_gt t 0 with a|a
      · simp [max_eq_right a]
      rw [max_eq_left a.le,pow_two,←mul_assoc,inv_mul_cancel₀ a.ne',one_mul,Real.norm_of_nonneg a.le]
    have c : Continuous (fun t : ℝ => max t 0) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [max_eq_left l.le]
  have a : HasDerivAt (fun y : ℝ => y^2) (2*s) s := by simpa using (hasDerivAt_id' s).fun_pow 2
  apply a.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds l] with y hy
  rw [max_eq_left (le_of_lt hy)]

theorem cubic_smooth : ContDiff ℝ 2 cubic := by
  have j : ContDiff ℝ 1 (fun y : ℝ => (max y 0)^2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun _ => (pos_square _).differentiableAt,?_⟩
    rw [funext fun s => (pos_square s).deriv]
    fun_prop
  rw [show (2:WithTop ℕ∞) = 1 + 1 by norm_num,contDiff_succ_iff_deriv]
  refine ⟨fun _ => (cubic_deriv _).differentiableAt,fun h => by simp at h,?_⟩
  rw [funext fun s => (cubic_deriv s).deriv]
  exact contDiff_const.mul j

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
