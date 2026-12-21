/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularAction
public import PlasmaLean.Theory.Circular.ActionComparison
public import PlasmaLean.Theory.Circular.ProfileWeight

/-! # Comparing strength and arclength on two actual circular flows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p q : Poly} {θ x y : ℝ} {j : ℕ}

def gap (g : Flow p π) (θ x y e t : ℝ) := 2-cos θ-g.strength x y e t

/-- Uniform normalized difference on the entire angular window. -/
def Leading (j : ℕ) (A B : ℝ → ℝ → ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
    |(A e t - B e t) / e^j - V t| < δ

variable {A B : ℝ → ℝ → ℝ} {V : ℝ → ℝ}

theorem Leading.limit (h : Leading j A B V) (t : ℝ) (ht : t ∈ Icc (-π) π) :
    Tendsto (fun e => (A e t - B e t) / e^j) (𝓝[≠] 0) (𝓝 (V t)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [h δ hd] with e he
  rw [Real.dist_eq]
  exact he t ht

theorem Leading.bound (h : Leading j A B V) (hv : ContinuousOn V (Icc (-π) π)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |A e t - B e t| ≤ K * |e^j| := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine ⟨1+|M|,by positivity,?_⟩
  filter_upwards [h 1 one_pos,self_mem_nhdsWithin] with e he hn t ht
  have hp : 0 < |e^j| := abs_pos.mpr (pow_ne_zero _ (show e ≠ 0 from hn))
  rw [← div_le_iff₀ hp,← abs_div]
  have ht' : |V t| ≤ |M| := (hm t ht).trans (le_abs_self M)
  exact (norm_le_norm_sub_add _ (V t)).trans (add_le_add (he t ht).le ht')

theorem profiles (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (ht : θ ∈ Ioo 0 π) (hj : 0 < j) (hv : ContinuousOn V (Icc (-π) π))
    (hl : Leading j (f.length x y) (g.length x y) V)
    (hs : Leading j (f.gap θ x y) (g.gap θ x y) (fun t => (2-cos t)*V t)) :
    ∃ M K, Clipped.Profiles θ j (g.length x y) (f.length x y) (g.gap θ x y)
      (f.gap θ x y) V (fun t => (2-cos t)*V t) M K := by
  obtain ⟨A,hA,reg⟩ := g.regular hh hp x y
  obtain ⟨_,_,reg'⟩ := f.regular ih iq x y
  obtain ⟨B,hB,lb⟩ := hl.bound hv
  obtain ⟨C,_,sb⟩ := hs.bound (ContinuousOn.mul (by fun_prop) hv)
  refine ⟨A+3,max B C,ht,hj,by positivity,le_max_of_le_left hB,?_,?_,?_⟩
  · filter_upwards [reg.filter_mono nhdsWithin_le_nhds,reg'.filter_mono nhdsWithin_le_nhds,
      lb,sb,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)] with e he he' l s small
    refine ⟨he.2.1,he'.2.1,continuousOn_const.sub he.1,continuousOn_const.sub he'.1,?_⟩
    intro t hm
    refine ⟨?_,?_,(l t hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      (s t hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
    · have b := (he.2.2 t hm).2
      rw [(g.base hp x y t hm).2] at b
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at small
      have u := norm_le_norm_sub_add (g.length x y e t) 1
      simp only [Real.norm_eq_abs,abs_one] at u
      nlinarith
    · have u : 0 ≤ f.strength x y e t := norm_nonneg _
      unfold gap
      apply sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith [neg_one_le_cos θ]⟩
  · intro δ hδ
    filter_upwards [g.near_axis hh hp x y δ hδ] with e he t hm
    obtain ⟨a,d,b,c⟩ := he t hm
    refine ⟨?_, -d,b.const_sub _,?_⟩
    · rw [gap,show 2-cos θ-g.strength x y e t-(cos t-cos θ) =
        -(g.strength x y e t-(2-cos t)) by ring,abs_neg]
      exact a
    · rw [show -d+sin t = -(d-sin t) by ring,abs_neg]
      exact c
  · intro t hm
    have hm' := Ioo_subset_Icc_self (Ioo_subset_Ioo (neg_le_neg ht.2.le) ht.2.le hm)
    refine ⟨?_,hl.limit t hm',hs.limit t hm'⟩
    have c := (g.variations hh hp x y t hm').2.continuousAt.tendsto
    rw [(g.base hp x y t hm').2] at c
    exact c.mono_left nhdsWithin_le_nhds

/-- The first differing order of two actual one-pass actions, from the
corresponding normalized differences in arclength and mirror gap. -/
theorem action_leading (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (ht : θ ∈ Ioo 0 π) (hj : 0 < j) {W : ℝ → ℝ} (hw : ContinuousOn W (Icc (-π) π))
    (hl : Leading j (f.length x y) (g.length x y) (fun t => W t / √(2-cos t)))
    (hs : Leading j (f.gap θ x y) (g.gap θ x y) (fun t => (2-cos t)*(W t / √(2-cos t)))) :
    Tendsto (fun e => (f.action θ x y e - g.action θ x y e) / e^j) (𝓝[≠] 0)
      (𝓝 (∫ t in -θ..θ, weight 2 θ t * W t)) := by
  have hv := hw.div (show ContinuousOn (fun t => √(2-cos t)) (Icc (-π) π) by fun_prop)
    (fun t _ => (sqrt_pos.mpr (by linarith [cos_le_one t])).ne')
  obtain ⟨M,K,h⟩ := g.profiles f hh hp ih iq ht hj hv hl hs
  obtain ⟨hi,he⟩ := Clipped.weighted ht (hw.mono (Icc_subset_Icc (neg_le_neg ht.2.le) ht.2.le))
  rw [← he]
  exact h.compare hi

open Control

/-- For the quadratic response the limiting integral is the selected
quadratic form once the two profile limits are identified. -/
theorem cubic_action (g : Flow p π) (f : Flow q π)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (ih : IsHarmonic q) (iq : Seed.Fits q)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0)
    (s x y u v : ℝ) (a : Program) {W Z : ℝ → ℝ}
    (h : ∀ t, Driven W Z (fun z => (normalizedForce a s x y z).1)
      (fun z => (normalizedForce a s x y z).2) t)
    (hw : W 0 = 0) (hz' : Z 0 = 0)
    (hl : Leading 2 (f.length u v) (g.length u v) (fun t => W t / √(2-cos t)))
    (hs : Leading 2 (f.gap θ u v) (g.gap θ u v) (fun t => (2-cos t)*(W t / √(2-cos t)))) :
    Tendsto (fun e => (f.action θ u v e - g.action θ u v e) / e^2) (𝓝[≠] 0)
      (𝓝 (form (quadratic θ s a) x y)) := by
  rw [quadratic_driven ht hz s x y a (fun t _ => h t) hw hz']
  exact g.action_leading f hh hp ih iq ht (by norm_num : 0 < (2:ℕ))
    (fun t _ => (h t).1.continuousAt.continuousWithinAt) hl hs

end PlasmaLean.Circular.Construction.Flow
