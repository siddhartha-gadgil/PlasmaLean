/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianGeometry
public import PlasmaLean.Design.CircularMeridianMean

/-! # Prescribing the circulation along the magnetic axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Set

def linkField (μ I : ℝ) := filamentField μ I link 0 (2*π)

def axisPeriod (B : Space → Space) :=
  ∫ θ in (0:ℝ)..2*π, inner ℝ (B (Axis.circle θ)) (Axis.tangent θ)

private theorem link_pair (θ t : ℝ) :
    inner ℝ (filamentKernel link t (Axis.circle θ)) (Axis.tangent θ) = kernel θ t := by
  rw [filamentKernel,real_inner_smul_left,link_dot,kernel,factor,← link_distance,
    Real.sqrt_sq (norm_nonneg _)]

theorem link_axis (μ I : ℝ) :
    axisPeriod (linkField μ I) =
      (μ*I/(4*π)) * ∫ θ in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, kernel θ t := by
  rw [axisPeriod,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have cs : ContDiff ℝ 1 link := (ring_smooth _ _ _ _).of_le (by simp)
  have h := filamentKernel_continuousOn link (Axis.circle θ) (uIcc 0 (2*π))
    cs.continuous.continuousOn (cs.continuous_deriv le_rfl).continuousOn
    (fun t _ => norm_pos_iff.mp (zero_lt_one.trans_le (link_clear θ t)))
  have tr := (innerSL ℝ (Axis.tangent θ)).intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) h.intervalIntegrable
  simp only [linkField,filamentField,real_inner_smul_left]
  rw [real_inner_comm]
  simp only [innerSL_apply_apply] at tr
  rw [← tr]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simpa only [real_inner_comm (Axis.tangent θ)] using link_pair θ t

theorem link_axis_neg {μ : ℝ} (hp : 0 < μ) : axisPeriod (linkField μ 1) < 0 := by
  rw [link_axis]
  exact mul_neg_of_pos_of_neg (by positivity) negative_mean

theorem link_scaled {μ : ℝ} (hp : 0 < μ) (d : ℝ) :
    axisPeriod (linkField μ (d / axisPeriod (linkField μ 1))) = d := by
  have hn := (link_axis_neg hp).ne
  calc
    _ = (d / axisPeriod (linkField μ 1)) * axisPeriod (linkField μ 1) := by
      rw [link_axis,link_axis]
      ring
    _ = d := div_mul_cancel₀ d hn

end PlasmaLean.Circular.CoilControl
