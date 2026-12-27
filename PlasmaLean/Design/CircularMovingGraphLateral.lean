/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralReplacement

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {A : Space → ℝ}

theorem retime {P : Space × ℝ → Prop} (h : ∀ᵐ q ∂cylinder x T, P q) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ y ∂volume.restrict (ball x t),
      P (y,t-‖y-x‖) := by
  unfold cylinder at h
  rw [Measure.prod_restrict,ae_restrict_iff' (measurableSet_closedBall.prod measurableSet_Ioc)] at h
  have l := (shear_preserve x).quasiMeasurePreserving.ae h
  have s := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))).quasiMeasurePreserving.ae l
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod s),
    ae_restrict_mem measurableSet_Icc] with t m ht
  filter_upwards [ae_restrict_of_ae m,ae_restrict_mem measurableSet_ball] with y hy b
  rw [mem_ball,dist_eq_norm] at b
  exact hy ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact b.le.trans ht.2),
    sub_pos.mpr b,(sub_le_self _ (norm_nonneg _)).trans ht.2⟩

theorem side_int (h : Integrable U (cylinder x T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IntegrableOn (fun y => U (y,t-‖y-x‖)) (ball x t) := by
  have j := Integrable.prod_left_ae (μ := volume) (ν := volume) (sheet_integrable h)
  filter_upwards [ae_restrict_of_ae j,ae_restrict_mem measurableSet_Icc] with t i ht
  refine i.integrableOn.congr_fun ?_ measurableSet_ball
  intro y b
  rw [mem_ball,dist_eq_norm] at b
  have a : shear x (y,t) ∈ closedBall x T ×ˢ Ioc 0 T :=
    ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact b.le.trans ht.2),
      sub_pos.mpr b,(sub_le_self _ (norm_nonneg _)).trans ht.2⟩
  exact indicator_of_mem a U

/-- Quantitative lateral estimate for the full discrepancy W after a smooth
planar replacement g and a uniform omitted-momentum cost δ. -/
theorem Inputs.full (r : Inputs x T v U F A G) (hv : v < 1)
    {W : Space × ℝ → ℝ} {δ R : ℝ} {g : ℝ × ℝ → ℝ}
    (pd : 0 ≤ δ) (hz : |x 2|+T ≤ R) (pw : ∀ q, 0 ≤ W q)
    (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R))
    (j : ∀ t ∈ Icc 0 T, Integrable (plane g x t))
    (cmp : ∀ᵐ q ∂cylinder x T, W q ≤ U q + g (q.2,q.1 2) + δ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∫ y in ball x t, W (y,t-‖y-x‖)) ≤ budget x T A G / (1-v) +
        2*π*T*(∫ q in Icc 0 T ×ˢ Icc (-R) R, |g q|) + volume.real (ball x T)*δ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,r.lateral hv,side_int r.mass,
    retime cmp] with t ht lat i m
  have ag := j t ht
  have u := replacement ag ht.2 ((add_le_add_right ht.2 _).trans hz) (ht.1.trans ht.2) ig
  have bg := (integrable_indicator_iff measurableSet_ball).mp ag
  have k : IntegrableOn (fun _ => δ) (ball x t) :=
    integrableOn_const measure_ball_lt_top.ne
  have a : IntegrableOn (fun y => U (y,t-‖y-x‖) + g (t-‖y-x‖, y 2)) (ball x t) := i.add bg
  have b := integral_mono_of_nonneg (ae_of_all _ fun y => pw (y,t-‖y-x‖))
    (a.add k) m
  simp only [Pi.add_apply] at b
  rw [integral_add a k,integral_add i bg,setIntegral_const,smul_eq_mul] at b
  refine b.trans (add_le_add (add_le_add ?_ u) ?_)
  · rw [le_div_iff₀ (sub_pos.mpr hv),mul_comm]
    exact lat
  exact mul_le_mul_of_nonneg_right (measureReal_mono (ball_subset_ball ht.2)
    measure_ball_lt_top.ne) pd

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
