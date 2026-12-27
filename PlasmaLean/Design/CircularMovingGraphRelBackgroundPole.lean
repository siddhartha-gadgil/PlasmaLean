/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundFamily
public import PlasmaLean.Design.CircularMovingNewtonMass
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Newtonian Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

def negative (r : ℝ) (z : Space) := (-(r⁻¹^2)) • P (r⁻¹ • z)

theorem negative_le {r : ℝ} (pr : 0 < r) (z : Space) :
    ‖negative r z‖ ≤ 3 * (‖z‖^2)⁻¹ := by
  by_cases a : r ≤ ‖z‖
  · have e := (pole_outside univ 0 pr (x := z) (by simpa using a)).2
    simp only [pole,sub_zero] at e
    have p := pr.trans_le a
    rw [negative,e,norm_neg,inverseCube,norm_smul,Real.norm_of_nonneg (by positivity :
      0 ≤ (‖z‖^3)⁻¹)]
    field_simp
    norm_num
  by_cases e : z = 0
  · simp [negative,P,e]
  have p := norm_pos_iff.mpr e
  have t : ‖r⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),inv_mul_le_iff₀ pr,mul_one]
    exact le_of_not_ge a
  have v : ‖P (r⁻¹ • z)‖ ≤ 3 := by
    have g : ‖r⁻¹ • z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r⁻¹ • z)]
    rw [P,norm_smul,Newtonian.profile,ite_eq_left g,Real.norm_of_nonneg (by linarith :
      0 ≤ (5 - 3 * ‖r⁻¹ • z‖ ^ 2) / 2)]
    exact (mul_le_of_le_one_right (by linarith) t).trans (by nlinarith)
  rw [negative,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹^2)]
  refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
  rw [mul_comm,inv_pow]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity : 0 < ‖z‖^2)
    (pow_le_pow_left₀ p.le (le_of_not_ge a) 2) |>.trans_eq (by rw [one_div]) |>.trans'
    (by rw [one_div])) (by norm_num)

theorem negative_limit (y : Space) {A : Space → Space →L[ℝ] ℝ}
    (c : Continuous A) (k : HasCompactSupport A) :
    Tendsto (fun r => ∫ x, A x (negative r (x-y))) (𝓝[>] 0)
      (𝓝 (∫ x, A x (-inverseCube (x-y)))) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  obtain ⟨R,h⟩ := k.isCompact.exists_bound_of_continuousOn
    (show Continuous (fun x => x-y) by fun_prop).continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C * (3 * part (|R|+1) (x-y)))
  · exact Eventually.of_forall fun r => (c.clm_apply
      ((continuous_const (y := -(r⁻¹^2))).smul (regular_P.continuous.comp (show Continuous (fun x => r⁻¹ • (x-y)) by fun_prop)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards with x
    have pc := (norm_nonneg _).trans (b x)
    by_cases hx : x ∈ tsupport A
    · have l : x-y ∈ ball (0:Space) (4 * (|R|+1)) := by
        rw [mem_ball,dist_zero_right]
        linarith [h x hx,le_abs_self R,abs_nonneg R]
      rw [part,indicator_of_mem l]
      exact ((A x).le_opNorm _).trans (mul_le_mul (b x) (negative_le hr _) (norm_nonneg _) pc)
    rw [image_eq_zero_of_notMem_tsupport hx]
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg pc (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => by positivity) _))
  · exact (((part_int _).comp_sub_right y).const_mul 3).const_mul C
  · filter_upwards [show ∀ᵐ x : Space, x ≠ y by rw [ae_iff]; simp] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with r pr h
    exact congrArg (A x) (pole_outside univ y pr h.le).2.symm

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
