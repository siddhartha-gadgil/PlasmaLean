/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRadialParts

/-! # Uniform response bound in terms of the measured density gradient -/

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

namespace Radial

variable {cap : ℝ} (p : Profile mass cap) {P : ℝ → Measure ℝ} {θ J : ℝ → ℝ} {L : ℝ}

def Bounded (p : Profile mass cap) (L : ℝ) :=
  ∀ r ∈ Icc 0 edge, |deriv (line p) r| ≤ L

theorem bounded : ∃ L > (0:ℝ), Bounded p L := by
  obtain ⟨L,k⟩ := (isCompact_Icc (a:=0) (b:=edge)).bddAbove_image
    ((line_smooth p).continuous_deriv le_rfl).abs.continuousOn
  exact ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun r hr => le_trans (k (mem_image_of_mem _ hr)) (le_max_right _ _)⟩

theorem derivative_cont : Continuous (fun r => r / energy r) :=
  continuous_id.div smooth.continuous (fun r => (energy_pos r).ne')

theorem radial_substitution (c : Continuous J) :
    (∫ r in (0:ℝ)..edge, |J (kinetic r)| * (r / energy r)) = ∫ k in (0:ℝ)..55, |J k| := by
  have a := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=edge)
    (fun r _ => derivative r) derivative_cont.continuousOn c.abs
  rw [at_zero,at_edge] at a
  exact a

theorem area_range : area ∈ Icc (0:ℝ) 13 := by
  rw [area,EuclideanSpace.volume_real_ball_fin_three _ zero_le_one]
  norm_num [mem_Icc]
  constructor <;> linarith only [Real.pi_pos,Real.pi_lt_d2]

private theorem radial_bound (b : Bounded p L) (pl : 0 ≤ L) (c : ContDiff ℝ 1 J) :
    |∫ r in (0:ℝ)..edge, deriv (line p) r * current J r| ≤
      L * 566^2 * ∫ k in (0:ℝ)..55, |J k| := by
  rw [← radial_substitution c.continuous,← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm edge_pos.le)
  have f := ((line_smooth p).continuous_deriv le_rfl).mul (current_smooth c).continuous
  have k : Continuous kinetic := smooth.continuous.sub continuous_const
  have g := continuous_const (y:=L * 566^2) |>.mul ((c.continuous.comp k).abs.mul derivative_cont)
  apply intervalIntegral.integral_mono_on edge_pos.le (f.norm.intervalIntegrable _ _)
    (g.intervalIntegrable _ _)
  intro r hr
  have e := energy_pos r
  have u : energy r ≤ 566 := by
    have j := increasing.monotoneOn hr.1 edge_pos.le hr.2
    rw [at_edge,kinetic] at j
    have m : mass < 511 := mass_bounds.2.1
    linarith only [j,m]
  have v := b r hr
  have w := hr.1
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,current,abs_mul,abs_mul,abs_of_pos e,abs_of_nonneg w]
  calc
    _ = |deriv (line p) r| * energy r ^ 2 * (|J (kinetic r)| * (r / energy r)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul v (pow_le_pow_left₀ e.le u 2) (sq_nonneg _) pl) (by positivity)

/-- No derivative of the occupation function or line profile appears
in the estimate. The constant L controls the measured electron law. -/
theorem Overlap.bound (a : Overlap P θ J) (hc : cap ≤ 55) (b : Bounded p L) (pl : 0 ≤ L) :
    |p.mean (heating mass P θ)| ≤ 4.2e6 * L * ∫ k in (0:ℝ)..55, |J k| := by
  rw [a.parts p hc,abs_mul,abs_neg,abs_of_nonneg area_range.1]
  apply le_trans (mul_le_mul area_range.2 (radial_bound p b pl a.smooth) (abs_nonneg _)
    (by norm_num))
  have j := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (0:ℝ) ≤ 55)
    (fun x _ => abs_nonneg (J x))
  linarith only [mul_nonneg pl j]

end Radial

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
