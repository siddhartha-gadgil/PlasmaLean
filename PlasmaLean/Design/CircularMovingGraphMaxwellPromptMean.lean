/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSlope
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSphere

/-! # Spherical means of translated compact detectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

open Real
variable {A B : Space → Space}

def rate (B A : Space → Space) (t : ℝ) (θ : Ray) :=
  (∫ s in Ioc (0:ℝ) 1, slope B A (s*t) θ) + slope B A t θ

/-- The radial primitive in Kirchhoff's formula. -/
theorem beam_loss (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) {t : ℝ} (p : 0 < t) (θ : Ray) :
    (∫ x, ⟪B x,A (x-t • (θ:Space)) - t • fderiv ℝ A (x-t • (θ:Space)) (θ:Space)⟫) =
      (∫ x, ⟪B x,A x⟫) - t * rate B A t θ := by
  have h : Continuous (fun s => slope B A s θ) := by
    have y := (slope_continuous c k m).comp (show Continuous (fun s : ℝ => (s, θ)) by fun_prop)
    simpa only [Function.comp_def] using y
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => averaged_deriv c k m r θ) (h.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at v
  simp only [beam,zero_smul,sub_zero] at v
  have a := detector_int c k m t θ
  simp_rw [inner_sub_right,real_inner_smul_right]
  change (∫ x, beam B A t θ x - t * derivative B A t θ x) = _
  rw [integral_sub a.1 (a.2.const_mul t),integral_const_mul,rate,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun r => slope B A r θ) p.ne',
    one_mul,zero_mul,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  simp only [beam,derivative,slope] at *
  linarith

theorem rate_int (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) (t : ℝ) :
    Integrable (rate B A t) sphereLaw := by
  have a : Continuous (fun z : Ray × ℝ => slope B A (z.2*t) z.1) := by
    have y := (slope_continuous c k m).comp (show Continuous (fun z : Ray × ℝ => (z.2*t,z.1)) by fun_prop)
    simpa only [Function.comp_def] using y
  have b : Continuous (slope B A t) := by
    have y := (slope_continuous c k m).comp (show Continuous (fun θ : Ray => (t,θ)) by fun_prop)
    exact y
  obtain ⟨M,e⟩ := (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn
    a.continuousOn
  have z : Integrable (fun z : Ray × ℝ => slope B A (z.2*t) z.1)
      (sphereLaw.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (integrable_const M).mono' a.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact e z ⟨mem_univ _,hz.1.le,hz.2⟩
  exact z.integral_prod_left.add (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
