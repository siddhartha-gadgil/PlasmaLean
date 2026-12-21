/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerSum

/-! # From Fourier decay to complex analyticity on the open strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

variable {a : Mode → ℂ} {A s σ : ℝ} {z : Angles}
    (d : Decay a A s 0) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ))

include d ha hs hu hz in
theorem Decay.analytic : AnalyticAt ℂ (series a) z := by
  let r : NNReal := ⟨σ/4,by positivity⟩
  have pr : 0 < r := by change (0:ℝ) < σ/4; positivity
  refine (show HasFPowerSeriesOnBall (series a) (expansion a z) z (r:ENNReal) from ?_).analyticAt
  refine ⟨FormalMultilinearSeries.le_radius_of_bound _ (36*A/σ^2) ?_,by positivity,?_⟩
  · intro n
    refine (mul_le_mul_of_nonneg_right (d.pieces ha hs hu hz n).2 (by positivity : 0 ≤ (σ/4)^n)).trans ?_
    calc
      _ = 36*A/σ^2 * (1/2:ℝ)^n := by
        rw [pow_add,div_pow,div_pow]
        field_simp
        ring_nf
        rw [mul_comm n, pow_mul]
        norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  · intro y hy
    apply d.diagonal ha hs hu hz
    rw [Metric.mem_eball,edist_dist,dist_zero_right] at hy
    rw [← ENNReal.ofReal_coe_nnreal] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < σ/4)).mp hy

theorem strip_analytic {f : Angular} (_pos : 0 < s) (p : 0 ≤ A) (h : StripFunction s A f) :
    AnalyticOnNhd ℂ f (strip s) := by
  intro x hx
  let δ := min 1 ((s-max |x.1.im| |x.2.im|)/4)
  have hp : 0 < δ := lt_min one_pos (by have := max_lt hx.1 hx.2; linarith)
  have le : δ ≤ 1 := min_le_left _ _
  have bd : δ ≤ (s-max |x.1.im| |x.2.im|)/4 := min_le_right _ _
  have m := le_max_left |x.1.im| |x.2.im|
  have n := le_max_right |x.1.im| |x.2.im|
  have sr : δ < s-δ := by linarith [abs_nonneg x.1.im]
  have rs : s-δ < s := by linarith
  have mem : x ∈ strip (s-δ-δ) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  apply ((h.decay (hp.trans sr) rs).analytic p hp le mem).congr
  exact (strip_open _).eventually_mem mem |>.mono (h.expand p rs hp le sr)

end PlasmaLean.Circular.CoilControl.Newton
