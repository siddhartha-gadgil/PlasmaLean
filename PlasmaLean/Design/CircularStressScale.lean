/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressBalance

/-! # Arbitrarily large pressure scales from a density-one set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open Set MeasureTheory Filter Topology

theorem choose_scale {T : Set ℝ} (pos : T ⊆ Ioi 0)
    (dense : Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1))
    {μ p q : ℝ} (pm : 0 < μ) (lt : q < p) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ t ∈ T, L^2 * t = μ*(p-q) := by
  have pq := sub_pos.mpr lt
  have tiny : ∀ᶠ h : ℝ in 𝓝[>] 0, h < μ*(p-q)/(M^2+1) :=
    (gt_mem_nhds (by positivity : (0:ℝ) < μ*(p-q)/(M^2+1)) : ∀ᶠ h in 𝓝 (0:ℝ),
      h < μ*(p-q)/(M^2+1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,hh,hv⟩ := (tiny.and (dense.eventually (lt_mem_nhds zero_lt_one))).exists
  have ne : (T ∩ Ioc 0 h).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hv
  obtain ⟨t,ht,_,th⟩ := ne
  have pt : 0 < t := pos ht
  have big : M^2 < μ*(p-q)/t := by
    rw [lt_div_iff₀ pt]
    exact lt_trans (by linarith : M^2*t < t*(M^2+1))
      ((lt_div_iff₀ (by positivity)).mp (th.trans_lt hh))
  refine ⟨Real.sqrt (μ*(p-q)/t),by positivity,?_,t,ht,?_⟩
  · refine (le_abs_self M).trans_lt ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) big
  · rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ pt.ne']

end PlasmaLean.Circular.Construction.Flow.Stress
