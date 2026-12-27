/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundState
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularCartesianBound

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff

open Metric

def raw (J : Space → Space) (x : Space) := ∫ y, currentKernel x y (J y)

theorem raw_meas {J : Space → Space} (m : Integrable J) :
    AEStronglyMeasurable (raw J) volume := by
  apply AEStronglyMeasurable.integral_prod_right' (f := fun z => currentKernel z.1 z.2 (J z.2))
  have c : Continuous (fun z : Space × Space => z.1 - z.2) := by fun_prop
  exact (by fun_prop : Measurable (fun z : Space × Space => (‖z.1-z.2‖^3)⁻¹)).aestronglyMeasurable.smul
    (continuous_cross.comp_aestronglyMeasurable
      (m.aestronglyMeasurable.comp_snd.prodMk c.aestronglyMeasurable))

theorem kernel_size (x y v : Space) : ‖currentKernel x y v‖ ≤ (‖x-y‖^2)⁻¹ * ‖v‖ := by
  rw [currentKernel,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖x-y‖^3)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_cross_le _ _) (by positivity)).trans_eq ?_
  by_cases h : ‖x-y‖ = 0
  · simp [h]
  field_simp

def part (R : ℝ) (x : Space) := (ball (0 : Space) (4*R)).indicator
  (fun z => (‖z‖^2)⁻¹) x

theorem part_int (R : ℝ) : Integrable (part R) := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp [Space]) (by norm_num [Space])
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^2)⁻¹),one_mul,
      Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  · exact (by fun_prop : Measurable _).aestronglyMeasurable

variable {J : Space → Space} {R C : ℝ}

theorem raw_near (p : 1 ≤ R) (supp : ∀ y, J y ≠ 0 → ‖y‖ ≤ R)
    (b : ∀ y, ‖J y‖ ≤ C) (x : Space) (hx : ‖x‖ ≤ 2 * R) :
    ‖raw J x‖ ≤ (∫ y, part R y) * C := by
  rw [← integral_sub_left_eq_self (part R) volume x,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((part_int R).comp_sub_left x |>.mul_const C)
  filter_upwards with y
  apply (kernel_size x y (J y)).trans
  by_cases h : J y = 0
  · have pc := (norm_nonneg _).trans (b 0)
    rw [h,norm_zero,mul_zero]
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) pc
  have z : x-y ∈ ball (0 : Space) (4*R) := by
    rw [mem_ball,dist_zero_right]
    linarith [norm_sub_le x y,supp y h]
  rw [part,indicator_of_mem z]
  exact mul_le_mul_of_nonneg_left (b y) (by positivity)

theorem raw_far (p : 1 ≤ R) (supp : ∀ y, J y ≠ 0 → ‖y‖ ≤ R)
    (m : Integrable J) (x : Space) (hx : 2 * R < ‖x‖) :
    ‖raw J x‖ ≤ (8 / (1 + ‖x‖^2)) * (∫ y, ‖J y‖) := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (m.norm.const_mul _)
  filter_upwards with y
  apply (kernel_size x y (J y)).trans
  by_cases h : J y = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have d : ‖x‖ ≤ 2 * ‖x-y‖ := by linarith [norm_sub_norm_le x y,supp y h]
  have a : 1 < ‖x-y‖ := by linarith
  have e : 0 < ‖x-y‖ := by linarith
  field_simp
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) d 2]

theorem raw_mem (p : 1 ≤ R) (supp : ∀ y, J y ≠ 0 → ‖y‖ ≤ R)
    (b : ∀ y, ‖J y‖ ≤ C) (m : Integrable J) : MemLp (raw J) 2 volume := by
  let s := closedBall (0 : Space) (2 * R)
  have cp : IsCompact s := isCompact_closedBall _ _
  have ms := raw_meas m
  have v : AEStronglyMeasurable (fun x => ‖raw J x‖^2) volume := ms.norm.pow 2
  apply (memLp_two_iff_integrable_sq_norm ms).mpr
  rw [← integrableOn_univ,← union_compl_self s,integrableOn_union]
  constructor
  · have f := (continuous_const (y := ((∫ y, part R y) * C)^2)).continuousOn.integrableOn_compact
      (μ := volume) cp
    apply f.mono' v.restrict
    filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (raw_near p supp b x (by simpa [s] using hx)) 2
  have dim : (Module.finrank ℝ Space : ℝ) < 4 := by norm_num [Space]
  have f := (integrable_rpow_neg_one_add_norm_sq (μ := volume) dim).const_mul
    ((8 * ∫ y, ‖J y‖)^2)
  apply f.integrableOn.mono' v.restrict
  filter_upwards [ae_restrict_mem cp.measurableSet.compl] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (raw_far p supp m x (by simpa [s] using hx)) 2).trans_eq ?_
  rw [show -(4:ℝ)/2 = -2 by norm_num,Real.rpow_neg (by positivity),Real.rpow_two]
  rw [← inv_pow]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
