/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapPeriod

/-! # Selecting the intermediate frequency on the required side -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

theorem retained_band {ι γ : ℝ} (hp : 0 < γ) (hg : γ ≤ 1) (hi : ι ∈ retained (2*γ) 1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      ∃ a ∈ retained γ 3, u^2 < |a-ι| ∧ |a-ι| < 2*u^2 ∧ 0 < ι*(a-ι) := by
  have lim : Tendsto (fun u : ℝ => 2*u^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have c : Continuous (fun u : ℝ => 2*u^2) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change 0 < u at hu
      change 0 < 2*u^2
      positivity
  have ev := lim.eventually (gap_density (by positivity) (by linarith) hi
    (show 1+2 ≤ 3 by norm_num) (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [ev,self_mem_nhdsWithin] with u small hu
  change 0 < u at hu
  rw [mul_div_cancel_left₀ γ two_ne_zero] at small
  have pick (l r : ℝ) (len : r-l = u^2) (hl : ι - 2*u^2 ≤ l) (hr : r ≤ ι + 2*u^2) :
      ∃ x ∈ Ioo l r, x ∈ retained γ 3 := by
    by_contra! h
    have sub : Ioo l r ⊆ discarded ι (2*u^2) γ 3 := by
      intro x hx
      exact ⟨abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]),h x hx⟩
    have e := (measure_mono sub).trans small
    rw [Real.volume_Ioo,len] at e
    exact e.not_gt ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hu)).mpr (by nlinarith))
  rcases (retained_irrational (by positivity) hi).ne_zero.lt_or_gt with neg|pos
  · obtain ⟨x,hx,mem⟩ := pick (ι-2*u^2) (ι-u^2) (by ring) le_rfl (by nlinarith)
    have d : x-ι < 0 := by nlinarith [hx.2]
    refine ⟨x,mem,?_,?_,mul_pos_of_neg_of_neg neg d⟩ <;>
      rw [abs_of_neg d] <;> linarith [hx.1,hx.2]
  · obtain ⟨x,hx,mem⟩ := pick (ι+u^2) (ι+2*u^2) (by ring) (by nlinarith) le_rfl
    have d : 0 < x-ι := by nlinarith [hx.1]
    refine ⟨x,mem,?_,?_,mul_pos pos d⟩ <;>
      rw [abs_of_pos d] <;> linarith [hx.1,hx.2]

end PlasmaLean.Circular.CoilControl
