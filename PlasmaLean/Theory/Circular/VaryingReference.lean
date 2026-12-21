/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Polar
public import PlasmaLean.Theory.Circular.AbsoluteAction

/-! # Reference expansion along moving launch directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set Real Filter MeasureTheory Topology
open Polar

private theorem launch_extend {R : P → ℝ → ℝ}
    (hr : ∀ z, ContinuousOn (R z) (Icc (-π) π))
    (lr : ∀ t, Lin (fun z => R z t)) :
    ∃ F : P × ℝ → ℝ, Continuous F ∧ ∀ z, ∀ t ∈ Icc (-π) π, F (z,t) = R z t := by
  have hπ := neg_le_self pi_pos.le
  let a := fun z => IccExtend hπ (fun t => R z t)
  have ha (z : P) : Continuous (a z) :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp (hr z))
  refine ⟨fun w => w.1.1 * a (1,0) w.2 + w.1.2 * a (0,1) w.2, by fun_prop, ?_⟩
  intro z t ht
  simpa only [a,IccExtend_of_mem _ _ ht,smul_eq_mul] using (lr t z).symm

theorem launch_small {R : P → ℝ → ℝ}
    (hr : ∀ z, ContinuousOn (R z) (Icc (-π) π))
    (lr : ∀ t, Lin (fun z => R z t))
    {z : ℝ → P} {v : P} (hz : Tendsto z (𝓝[≠] 0) (𝓝 v)) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, |e*R (z e) t| < 1 := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr (1,0))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr (0,1))
  have he : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := he.abs.mul (((continuous_fst.continuousAt.tendsto.comp hz).abs.mul_const A).add ((continuous_snd.continuousAt.tendsto.comp hz).abs.mul_const B))
  filter_upwards [hs.eventually (gt_mem_nhds (show |(0:ℝ)| * (|v.1| * A+|v.2| * B) < 1 by simp))]
    with e h t ht
  have ht₁ : |R (1,0) t| ≤ A := by simpa using hA t ht
  have ht₂ : |R (0,1) t| ≤ B := by simpa using hB t ht
  rw [abs_mul,show R (z e) t = _ from lr t (z e)]
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ht₂ (abs_nonneg _))

/-- The reference expansion remains valid when the launch varies towards
a fixed direction, without any regularity on the approach. -/
theorem varying_reference {θ : ℝ} {R U : P → ℝ → ℝ}
    (hr : ∀ z, ContinuousOn (R z) (Icc (-π) π))
    (hu : ∀ z, ContinuousOn (U z) (Icc (-π) π))
    (lr : ∀ t, Lin (fun z => R z t)) (lu : ∀ t, Lin (fun z => U z t))
    {z : ℝ → P} {v : P} (hz : Tendsto z (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun e : ℝ => ((∫ t in -π..π,
      (1+e*U (z e) t)*√((cos t-cos θ)*(1+e*R (z e) t))) -
      (∫ t in -π..π, √(cos t-cos θ)) -
      e*(∫ t in -π..π, √(cos t-cos θ)*(U (z e) t+R (z e) t/2))) / e^2) (𝓝[≠] 0)
      (𝓝 (∫ t in -π..π, √(cos t-cos θ)*(U v t*R v t/2-(R v t)^2/8))) := by
  obtain ⟨r,cr,er⟩ := launch_extend hr lr
  obtain ⟨u,cu,eu⟩ := launch_extend hu lu
  let F := fun w : ℝ × P => fun t : ℝ => √(cos t - cos θ) *
      (u (w.2,t)*r (w.2,t)/(1+√(1+w.1*r (w.2,t))) -
      r (w.2,t)^2/(2*(1+√(1+w.1*r (w.2,t)))^2))
  have hf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop (disch := intros; positivity)
  have hπ : -π ≤ π := neg_le_self pi_pos.le
  have hzero : (∫ t in -π..π, F (0,v) t) =
      ∫ t in -π..π, √(cos t-cos θ)*(U v t*R v t/2-(R v t)^2/8) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hπ] at ht
    norm_num [F,er v t ht,eu v t ht]
  rw [← hzero]
  have te : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf (-π) π
  apply (hc.continuousAt.tendsto.comp (te.prodMk_nhds hz)).congr'
  filter_upwards [launch_small hr lr hz, self_mem_nhdsWithin] with e he hn
  have hR := hr (z e)
  have hU := hu (z e)
  have i₁ : IntervalIntegrable (fun t => (1+e*U (z e) t)*√((cos t-cos θ)*(1+e*R (z e) t))) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hπ]
    fun_prop
  have i₂ : IntervalIntegrable (fun t => √(cos t-cos θ)) volume (-π) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i₃ : IntervalIntegrable (fun t => √(cos t-cos θ)*(U (z e) t+R (z e) t/2)) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hπ]
    fun_prop
  rw [← intervalIntegral.integral_sub i₁ i₂, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i₁.sub i₂) (i₃.const_mul e), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hπ] at ht
  have hpos : 0 ≤ 1+e*R (z e) t := by linarith [(abs_lt.mp (he t ht)).1]
  simpa only [F,Function.comp_apply, er _ t ht, eu _ t ht] using
    (aligned_rational _ (U (z e) t) (cos t-cos θ) hn hpos).symm

end PlasmaLean.Circular.Clipped
