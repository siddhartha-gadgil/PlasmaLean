/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

/-! # Passing to the limit across two moving mirror collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Real Set MeasureTheory Filter Topology intervalIntegral


private theorem primitive {u : ℝ → ℝ} {a b x y : ℝ} (hi : IntervalIntegrable u volume a b)
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ t in x..y, u t) = (∫ t in a..y, u t) - ∫ t in a..x, u t := by
  rw [← uIcc_of_le hab] at hx hy
  exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
    (hi.mono_set (uIcc_subset_uIcc hx hy)))

private theorem trim {θ : ℝ} {D : ℝ → ℝ} (ht : 0 < θ)
    (hd : IntervalIntegrable D volume (-θ) θ) :
    Tendsto (fun δ => ∫ t in (-θ+δ)..(θ-δ), D t) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t in -θ..θ, D t)) := by
  have he : -θ ≤ θ := by linarith
  have cp := continuousOn_primitive_interval' hd left_mem_uIcc
  rw [uIcc_of_le he] at cp
  have tid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun δ : ℝ => -θ+δ) (𝓝[>] (0:ℝ)) (𝓝[Icc (-θ) θ] (-θ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x := -θ)).add tid, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    constructor <;> linarith [hδ.1,hδ.2]
  have hr : Tendsto (fun δ : ℝ => θ-δ) (𝓝[>] (0:ℝ)) (𝓝[Icc (-θ) θ] θ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x := θ)).sub tid, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    constructor <;> linarith [hδ.1,hδ.2]
  have h := ((cp θ (right_mem_Icc.mpr he)).tendsto.comp hr).sub
    ((cp (-θ) (left_mem_Icc.mpr he)).tendsto.comp hl)
  simp only [Function.comp_def, integral_same, sub_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hl).2, (tendsto_nhdsWithin_iff.mp hr).2]
    with δ hδ hδ'
  exact (primitive hd he hδ hδ').symm

private theorem split_collars {θ δ : ℝ} {u : ℝ → ℝ}
    (hδ : 0 < δ) (hδ' : δ < θ) (hδ'' : δ < π-θ)
    (hi : IntervalIntegrable u volume (-π) π)
    (hz : ∀ t ∈ Icc (-π) π, θ+δ ≤ |t| → u t = 0) :
    (∫ t in -π..π, u t) = (∫ t in -θ-δ..-θ+δ, u t) +
      (∫ t in -θ+δ..θ-δ, u t) + ∫ t in θ-δ..θ+δ, u t := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have a : -θ-δ ∈ Icc (-π) π := by constructor <;> linarith
  have b : -θ+δ ∈ Icc (-π) π := by constructor <;> linarith
  have c : θ-δ ∈ Icc (-π) π := by constructor <;> linarith
  have d : θ+δ ∈ Icc (-π) π := by constructor <;> linarith
  have left : (∫ t in -π..-θ-δ, u t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -π) (b := -θ-δ) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le a.1]
    intro t hm
    exact hz t ⟨hm.1,hm.2.trans a.2⟩ (by linarith [hm.2, neg_le_abs t])
  have right : (∫ t in θ+δ..π, u t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := θ+δ) (b := π) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le d.2]
    intro t hm
    exact hz t ⟨d.1.trans hm.1,hm.2⟩ (hm.1.trans (le_abs_self _))
  rw [primitive hi hπ d (right_mem_Icc.mpr hπ)] at right
  rw [primitive hi hπ a b,primitive hi hπ b c,primitive hi hπ c d]
  linarith

/-- Interior convergence and arbitrarily small integrated absolute errors
on both collars suffice for full convergence. The parameter threshold may
depend on the chosen collar width. -/
theorem two_collars {θ : ℝ} (ht : θ ∈ Ioo 0 π) {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (hi : ∀ᶠ e in 𝓝[≠] (0:ℝ), IntervalIntegrable (F e) volume (-π) π)
    (hd : IntervalIntegrable D volume (-θ) θ)
    (middle : ∀ δ : ℝ, 0 < δ → δ < θ →
      Tendsto (fun e => ∫ t in (-θ+δ)..(θ-δ), F e t) (𝓝[≠] 0)
        (𝓝 (∫ t in (-θ+δ)..(θ-δ), D t)))
    (outer : ∀ δ : ℝ, 0 < δ → δ < π-θ → ∀ᶠ e in 𝓝[≠] (0:ℝ),
      ∀ t ∈ Icc (-π) π, θ+δ ≤ |t| → F e t = 0)
    (tails : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[≠] (0:ℝ),
      ∀ b ∈ ({-θ,θ} : Set ℝ), (∫ t in b-δ..b+δ, |F e t|) ≤ ε) :
    Tendsto (fun e => ∫ t in -π..π, F e t) (𝓝[≠] 0) (𝓝 (∫ t in -θ..θ, D t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/4 := by linarith
  have near := Metric.tendsto_nhds.mp (trim ht.1 hd) (ε/4) hp
  have hsmall : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo 0 (min θ (π-θ)) :=
    Ioo_mem_nhdsGT (lt_min ht.1 (sub_pos.mpr ht.2))
  obtain ⟨δ,hδ,htail,hn⟩ := (hsmall.and ((tails (ε/4) hp).and near)).exists
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hδ.2
  filter_upwards [hi,outer δ hδ.1 hr,htail,Metric.tendsto_nhds.mp (middle δ hδ.1 hl) (ε/4) hp]
    with e he hz hb hm
  have small (b : ℝ) (h : b ∈ ({-θ,θ} : Set ℝ)) :
      |∫ t in b-δ..b+δ, F e t| ≤ ε/4 := by
    have bound := intervalIntegral.norm_integral_le_integral_norm
      (f := F e) (μ := volume) (show b-δ ≤ b+δ by linarith [hδ.1])
    simp only [Real.norm_eq_abs] at bound
    exact bound.trans (hb b h)
  rw [Real.dist_eq, split_collars hδ.1 hl hr he hz, abs_lt]
  rw [Real.dist_eq,abs_lt] at hm hn
  have ha := abs_le.mp (small (-θ) (by simp))
  have hb' := abs_le.mp (small θ (by simp))
  constructor <;> linarith

end PlasmaLean.Circular.Clipped
