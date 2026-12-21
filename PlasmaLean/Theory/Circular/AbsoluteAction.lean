/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.ActionComparison
public import PlasmaLean.Theory.Circular.AlignedAction
public import PlasmaLean.Theory.Circular.MirrorGap
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Absolute quadratic action coefficient at a stationary launch

Compare the true profile against a reference with factored gap and stationary
mirrors. The sign of the comparison is reversed when extracting the absolute
coefficient, since the true profile provides the uniform inverse-slope bound.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set MeasureTheory Real Filter Topology

/-- Continuous corrections yield an integrable variation at each regular mirror height. -/
theorem integrable_action_term {θ : ℝ} (ht : θ ∈ Ioo 0 π) {dL dG : ℝ → ℝ}
    (hl : ContinuousOn dL (Icc (-π) π)) (hg : ContinuousOn dG (Icc (-π) π)) :
    IntervalIntegrable (fun t =>
      dL t * √(cos t - cos θ) + dG t / (2 * √(cos t - cos θ))) volume (-θ) θ := by
  have hθ := neg_le_self ht.1.le
  have sub : uIcc (-θ) θ ⊆ Icc (-π) π := by
    rw [uIcc_of_le hθ]
    exact Icc_subset_Icc (neg_le_neg ht.2.le) ht.2.le
  apply IntervalIntegrable.add
  · exact ((hl.mono sub).mul (by fun_prop)).intervalIntegrable
  · have hi := ((mirror_gap ht).mono_set sub).intervalIntegrable
    apply (hi.continuousOn_mul ((hg.mono sub).div_const 2)).congr_uIoo
    intro t h
    rw [uIoo_of_le hθ] at h
    have ha : |t| ≤ θ := abs_le.mpr (Ioo_subset_Icc_self h)
    have hcos := strictAntiOn_cos.antitoneOn
      (show |t| ∈ Icc 0 π from ⟨abs_nonneg _,ha.trans ht.2.le⟩) (Ioo_subset_Icc_self ht) ha
    rw [cos_abs] at hcos
    dsimp
    rw [show 2-cos θ-(2-cos t) = cos t-cos θ by ring, abs_of_nonneg (sub_nonneg.mpr hcos)]
    ring

private theorem extract {A F : ℝ → ℝ} {a b c : ℝ}
    (hf : Tendsto (fun e => (F e - A 0 - e*a) / e^2) (𝓝[≠] 0) (𝓝 b))
    (hc : Tendsto (fun e => (F e - A e) / e^2) (𝓝[≠] 0) (𝓝 c))
    (ha : HasDerivAt A 0 0) :
    a = 0 ∧ Tendsto (fun e => (A e - A 0) / e^2) (𝓝[≠] 0) (𝓝 (b-c)) := by
  have hq : Tendsto (fun e => (A e - A 0 - e*a) / e^2) (𝓝[≠] 0) (𝓝 (b-c)) := by
    apply (hf.sub hc).congr'
    filter_upwards with e
    ring
  have hs : Tendsto (fun e => (A e - A 0) / e) (𝓝[≠] 0) (𝓝 a) := by
    have he : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hm := (he.mul hq).add_const a
    rw [zero_mul,zero_add] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with e hn
    have hne : e ≠ 0 := hn
    field_simp
    ring
  have hd : Tendsto (fun e => (A e - A 0) / e) (𝓝[≠] 0) (𝓝 0) := by
    simpa [smul_eq_mul,inv_mul_eq_div] using ha.tendsto_slope_zero
  have hz : a = 0 := tendsto_nhds_unique hs hd
  exact ⟨hz, by simpa [hz] using hq⟩

/-- For a stationary launch the first-order reference coefficient is forced
to vanish. The actual quadratic coefficient is the explicit aligned term
minus the first differing coefficient of the two profiles. -/
theorem absolute_action {θ M K : ℝ} {L G : ℝ → ℝ → ℝ} {U R dL dG : ℝ → ℝ}
    (hu : ContinuousOn U (Icc (-π) π)) (hr : ContinuousOn R (Icc (-π) π))
    (h : Profiles θ 2 L (fun e t => 1+e*U t) G (fun e t => (cos t-cos θ)*(1+e*R t))
      dL dG M K)
    (hdL : ContinuousOn dL (Icc (-π) π)) (hdG : ContinuousOn dG (Icc (-π) π))
    (hL : ∀ t ∈ Icc (-π) π, L 0 t = 1) (hG : ∀ t ∈ Icc (-π) π, G 0 t = cos t-cos θ)
    (hstat : HasDerivAt (fun e => ∫ t in -π..π, L e t * √(G e t)) 0 0) :
    Tendsto (fun e => ((∫ t in -π..π, L e t * √(G e t)) -
      (∫ t in -π..π, L 0 t * √(G 0 t))) / e^2) (𝓝[≠] 0)
      (𝓝 ((∫ t in -π..π, √(cos t-cos θ)*(U t*R t/2-(R t)^2/8)) -
          (∫ t in -θ..θ, dL t * √(cos t - cos θ) + dG t / (2 * √(cos t - cos θ))))) := by
  have hz : (∫ t in -π..π, L 0 t * √(G 0 t)) = ∫ t in -π..π, √(cos t-cos θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (neg_le_self pi_pos.le)] at ht
    dsimp
    rw [hL t ht,hG t ht,one_mul]
  have ha := aligned_action (θ := θ) hr hu
  rw [← hz] at ha
  exact (extract ha (h.compare (integrable_action_term h.ht hdL hdG)) hstat).2

/-- Stationarity forces the integrated linear term in the reference expansion to vanish. -/
theorem reference_stationary {θ M K : ℝ} {L G : ℝ → ℝ → ℝ} {U R dL dG : ℝ → ℝ}
    (hu : ContinuousOn U (Icc (-π) π)) (hr : ContinuousOn R (Icc (-π) π))
    (h : Profiles θ 2 L (fun e t => 1+e*U t) G (fun e t => (cos t-cos θ)*(1+e*R t))
      dL dG M K)
    (hdL : ContinuousOn dL (Icc (-π) π)) (hdG : ContinuousOn dG (Icc (-π) π))
    (hL : ∀ t ∈ Icc (-π) π, L 0 t = 1) (hG : ∀ t ∈ Icc (-π) π, G 0 t = cos t-cos θ)
    (hstat : HasDerivAt (fun e => ∫ t in -π..π, L e t * √(G e t)) 0 0) :
    (∫ t in -π..π, √(cos t-cos θ)*(U t+R t/2)) = 0 := by
  have hz : (∫ t in -π..π, L 0 t * √(G 0 t)) = ∫ t in -π..π, √(cos t-cos θ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (neg_le_self pi_pos.le)] at ht
    dsimp
    rw [hL t ht,hG t ht,one_mul]
  have ha := aligned_action (θ := θ) hr hu
  rw [← hz] at ha
  exact (extract ha (h.compare (integrable_action_term h.ht hdL hdG)) hstat).1

end PlasmaLean.Circular.Clipped
