/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCauchy


/-! # Common real evolution for uniformly bounded analytic data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Fields Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

variable {ι : Type*} {x : Plane} {f : ι → Plane → Space}

def UniformData (f : ι → Plane → Space) (x : Plane) :=
  ∃ (F : ι → Angles → Vector3) (r M : ℝ), 0 < r ∧
    (∀ i, AnalyticOnNhd ℂ (F i) (ball (embedPoint x) r)) ∧
    (∀ i, ∀ z ∈ ball (embedPoint x) r, ‖F i z‖ ≤ M) ∧
    ∀ᶠ y in 𝓝 x, ∀ i, project (F i (embedPoint y)) = f i y

theorem uniform_evolution {B C : Coefficient} (hb : AnalyticAt ℝ B x)
    (hc : AnalyticAt ℝ C x) (hf : UniformData f x) :
    ∃ (Y : ι → Plane × ℝ → Space) (D : ℝ),
      (∀ᶠ y in 𝓝 x, ∀ i, Y i (y,0) = f i y) ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ i, ContDiffAt ℝ 2 (Y i) p ∧ Evolves B C (Y i) p ∧
        ‖Y i p‖ ≤ D ∧ ‖fderiv ℝ (Y i) p‖ ≤ D := by
  obtain ⟨F,s,N,ps,an,bd,init⟩ := hf
  obtain ⟨A,a,act⟩ := lift_symbol hb hc
  obtain ⟨t,L,baseData⟩ := data_exists (f := fun _ => 0) a analyticAt_const
  let r := min t (s/2)
  let M := max L N
  have pr : 0 < r := lt_min baseData.rad (half_pos ps)
  have pm : 1 ≤ M := baseData.one.trans (le_max_left _ _)
  have h (i) : Data A (F i) (embedPoint x) r M := by
    have tsub : 2*r ≤ 2*t := by unfold r; gcongr; exact min_le_left _ _
    have ssub : 2*r ≤ s := by linarith [show r ≤ s/2 from min_le_right _ _]
    exact ⟨pr,pm,fun z hz => baseData.coeff z (ball_subset_ball tsub hz),
      fun z hz => an i z (ball_subset_ball ssub hz),
      fun z hz => (baseData.op z (ball_subset_ball tsub hz)).trans (le_max_left _ _),
      fun z hz => (bd i z (ball_subset_ball ssub hz)).trans (le_max_right _ _)⟩
  have pr' : 0 < radius r M := by
    have := zero_lt_one.trans_le pm
    unfold radius
    positivity
  let D := ‖project‖ * (64*M/radius r M) * ‖chart‖
  refine ⟨fun i => restrict (solution A (F i)),max (‖project‖ * (2*M)) D,?_,?_⟩
  · filter_upwards [init] with y e i
    change project (solution A (F i) (embedPoint y,0)) = _
    rw [initial,e i]
  have ev : ∀ᶠ p in 𝓝 (x,(0:ℝ)), chart p ∈ ball (embedPoint x,0) (radius r M/32) := by
    have eq : chart (x,0) = (embedPoint x,0) := by
      change (embedPoint x,((0:ℝ) : ℂ)) = _
      simp
    rw [← eq]
    exact (chart.continuous.tendsto _).eventually (ball_mem_nhds _ (by positivity))
  filter_upwards [ev,(continuous_fst.tendsto (x,(0:ℝ))).eventually act] with p hp op i
  obtain ⟨d,e⟩ := (h i).solve (p := chart p) (ball_subset_ball (by linarith) hp)
  obtain ⟨b0,b1,_⟩ := (h i).bounds hp
  refine ⟨?_,?_,?_,?_⟩
  · have q := (h i).smooth.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hp))
    exact project.contDiff.contDiffAt.comp p ((q.restrict_scalars ℝ).comp p chart.contDiff.contDiffAt)
  · unfold Evolves
    rw [restrict_deriv d,restrict_deriv d,restrict_deriv d]
    have ct : chart (0,1) = (0,1) := by simp [chart,base]
    have ca : chart ((1,0),0) = ((1,0),0) := by simp [chart,base]
    have cu : chart ((0,1),0) = ((0,1),0) := by simp [chart,base]
    rw [ct,ca,cu,e]
    exact op _
  · exact ((project.le_opNorm _).trans (mul_le_mul_of_nonneg_left b0
      (norm_nonneg _))).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    have pos := zero_lt_one.trans_le pm
    apply ContinuousLinearMap.opNorm_le_bound _ (by unfold D; positivity)
    intro v
    rw [restrict_deriv d]
    refine (project.le_opNorm _).trans ?_
    have b := (fderiv ℂ (solution A (F i)) (chart p)).le_opNorm (chart v)
    have b' := b.trans (mul_le_mul b1 (chart.le_opNorm v) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left b' (norm_nonneg project)).trans_eq (by unfold D; ring)

end PlasmaLean.Circular.Construction.Flow.Cauchy
