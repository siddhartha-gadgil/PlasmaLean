/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.VaryingReference

/-! # Comparing a quadratic expansion with its moving aligned profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Real
open scoped Topology

private theorem expansion_control {A B : ℝ → ℝ → ℝ} {a c : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hc : ContinuousOn c (Icc (-π) π)) (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ),
      ∀ t ∈ Icc (-π) π, |(A e t-a t-e*b e t)/e^2-c t| < δ)
    (limb : ∀ t, Tendsto (fun e => b e t) (𝓝[≠] 0) (𝓝 (v t)))
    (hb : ∀ e t, B e t = a t + e*b e t) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, |B e t - A e t| ≤ K*|e^2|) ∧
      ∀ t ∈ Icc (-π) π, Tendsto (fun e => A e t) (𝓝[≠] 0) (𝓝 (a t)) ∧
        Tendsto (fun e => (B e t - A e t)/e^2) (𝓝[≠] 0) (𝓝 (-c t)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have eq (e t : ℝ) : (B e t - A e t)/e^2 = -((A e t - a t - e*b e t)/e^2) := by
    rw [hb,← neg_div]
    ring
  refine ⟨|M|+1,by positivity,?_,?_⟩
  · filter_upwards [h 1 one_pos,self_mem_nhdsWithin] with e he hn t ht
    have hn' : e ≠ 0 := hn
    rw [← div_le_iff₀ (show 0 < |e^2| by positivity),← abs_div,eq,abs_neg]
    have hm := hM t ht
    rw [Real.norm_eq_abs] at hm
    exact (abs_le.mpr (by constructor <;>
      linarith [le_abs_self M, (abs_le.mp hm).1, (abs_le.mp hm).2,
        (abs_lt.mp (he t ht)).1, (abs_lt.mp (he t ht)).2]))
  · intro t ht
    have lim : Tendsto (fun e => (A e t-a t-e*b e t)/e^2) (𝓝[≠] 0) (𝓝 (c t)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [h δ hδ] with e he
      simpa [Real.dist_eq] using he t ht
    refine ⟨?_,lim.neg.congr' (Eventually.of_forall fun e => (eq e t).symm)⟩
    have te : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh := (lim.mul (te.pow 2)).add ((te.mul (limb t)).add_const (a t))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    have hn : e ≠ 0 := he
    rw [div_mul_cancel₀ _ (by positivity)]
    ring

private theorem launch_lim {U : Polar.P → ℝ → ℝ}
    (lu : ∀ t, Polar.Lin (fun z => U z t))
    {z : ℝ → Polar.P} {v : Polar.P} (hz : Tendsto z (𝓝[≠] 0) (𝓝 v)) (t : ℝ) :
    Tendsto (fun e => U (z e) t) (𝓝[≠] 0) (𝓝 (U v t)) := by
  have h : Continuous (fun w : Polar.P => U w t) := by
    apply (show Continuous (fun w : Polar.P => w.1 * U (1,0) t + w.2 * U (0,1) t)
      by fun_prop).congr
    exact fun w => (lu t w).symm
  exact h.continuousAt.tendsto.comp hz

/-- Comparison with aligned reference profiles for arbitrary convergent directions. -/
theorem varying_aligned_profiles {θ : ℝ} {L G : ℝ → ℝ → ℝ}
    {U R : Polar.P → ℝ → ℝ} {c d : ℝ → ℝ}
    (ht : θ ∈ Ioo 0 π)
    (hu : ∀ z, ContinuousOn (U z) (Icc (-π) π))
    (hr : ∀ z, ContinuousOn (R z) (Icc (-π) π))
    (lu : ∀ t, Polar.Lin (fun z => U z t)) (lr : ∀ t, Polar.Lin (fun z => R z t))
    {z : ℝ → Polar.P} {v : Polar.P} (hz : Tendsto z (𝓝[≠] 0) (𝓝 v))
    (hc : ContinuousOn c (Icc (-π) π)) (hd : ContinuousOn d (Icc (-π) π))
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(L e t-1-e*U (z e) t)/e^2-c t| < δ)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(G e t-(cos t-cos θ)-e*((cos t-cos θ)*R (z e) t))/e^2-d t| < δ)
    (reg : ∀ᶠ e in 𝓝[≠] (0:ℝ), ContinuousOn (L e) (Icc (-π) π) ∧
      ContinuousOn (G e) (Icc (-π) π))
    (near : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |G e t - (cos t - cos θ)| < δ ∧ ∃ v, HasDerivAt (G e) v t ∧ |v + sin t| < δ) :
    ∃ M K, Clipped.Profiles θ 2 L (fun e t => 1+e*U (z e) t) G
      (fun e t => (cos t-cos θ)*(1+e*R (z e) t)) (fun t => -c t) (fun t => -d t) M K := by
  obtain ⟨J,hJ,bl,ll⟩ := expansion_control (B := fun e t => 1+e*U (z e) t)
    (a := fun _ => 1) (b := fun e => U (z e)) (v := U v) hc hl (launch_lim lu hz) (by intros; rfl)
  obtain ⟨K,hK,bg,lg⟩ := expansion_control (B := fun e t => (cos t-cos θ)*(1+e*R (z e) t))
    (a := fun t => cos t-cos θ) (b := fun e t => (cos t-cos θ)*R (z e) t)
    (v := fun t => (cos t-cos θ)*R v t) hd hg
    (fun t => (launch_lim lr hz t).const_mul _) (by intros; ring)
  refine ⟨2+J,J+K,ht,by norm_num,by positivity,by positivity,?_,near,?_⟩
  · have ev : ∀ᶠ e in 𝓝 (0:ℝ), |e^2| < 1 :=
      (continuous_id.pow 2).abs.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [bl,bg,reg,ev.filter_mono nhdsWithin_le_nhds,
      Clipped.launch_small hu lu hz, Clipped.launch_small hr lr hz] with e hbl hbg h he hs htR
    obtain ⟨cl,cg⟩ := h
    have small (a : ℝ) (ha : |a| < 1) : |1+a| ≤ 2 := by
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hU := fun t ht => small _ (hs t ht)
    have hR := fun t ht => small _ (htR t ht)
    refine ⟨cl,continuousOn_const.add (continuousOn_const.mul (hu (z e))),cg,
      (continuous_cos.continuousOn.sub continuousOn_const).mul
        (continuousOn_const.add (continuousOn_const.mul (hr (z e)))),?_⟩
    intro t ht'
    refine ⟨?_,?_,(hbl t ht').trans ?_,(hbg t ht').trans ?_⟩
    · have hh := abs_sub_abs_le_abs_sub (L e t) (1+e*U (z e) t)
      rw [abs_sub_comm (L e t)] at hh
      linarith [hU t ht',hbl t ht',mul_le_of_le_one_right hJ he.le]
    · apply (sqrt_le_left (by positivity)).mpr
      have hcos : |cos t-cos θ| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_cos_le_one t,abs_cos_le_one θ])
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul hcos (hR t ht') (abs_nonneg _) (by norm_num)).trans (by nlinarith)
    · exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · intro t h
    have h' : t ∈ Icc (-π) π := ⟨by linarith [h.1,ht.2],by linarith [h.2,ht.2]⟩
    exact ⟨(ll t h').1,(ll t h').2,(lg t h').2⟩

end PlasmaLean.Circular.Construction.Flow
