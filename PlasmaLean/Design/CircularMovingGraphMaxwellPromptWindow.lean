/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCovariance

/-! # Uniform small-time bounds for delayed releases -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


/-- Uniform control down to age zero, needed when the switch depends on
the observation time. -/
theorem deficit_window {U : State} {D : ℝ}
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : ℝ, |a| ≤ 2*t →
      |deficit U a - D * abs a| ≤ ε*t := by
  obtain ⟨δ,hδ,b⟩ := Metric.tendsto_nhdsWithin_nhds.mp d (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hδ))] with t pt ht a ha
  have it : 0 < t := pt
  have jt : t < δ/2 := ht
  rcases eq_or_ne a 0 with h|h
  · subst a
    simp [deficit,free_zero,(mul_pos p it).le]
  have q := abs_pos.mpr h
  have w := b (show |a| ∈ Ioi (0:ℝ) from q)
    (by rw [Real.dist_eq,sub_zero,abs_abs]; linarith)
  rw [Real.dist_eq,div_sub' q.ne',abs_div,abs_abs,div_lt_iff₀ q,deficit_abs,mul_comm |a| D] at w
  nlinarith

theorem delayed_window {U : State} {D : ℝ}
    (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t,
      |(inner ℂ (electric (free a U)) (electric (free b U))).re -
        D*min a b| ≤ ε*t ∧
      |(inner ℂ (free a U - U) (free b U - U)).re -
        2*D*min a b| ≤ 3*ε*t := by
  filter_upwards [deficit_window d p] with t r a ha b hb
  obtain ⟨pa,qa⟩ := ha
  obtain ⟨pb,qb⟩ := hb
  have aa := abs_le.mp (r a (abs_le.mpr ⟨by linarith,by linarith⟩))
  have bb := abs_le.mp (r b (abs_le.mpr ⟨by linarith,by linarith⟩))
  have ab := abs_le.mp (r (a+b) (abs_le.mpr ⟨by linarith,by linarith⟩))
  have ba := abs_le.mp (r (a-b) (abs_le.mpr ⟨by linarith,by linarith⟩))
  rw [abs_of_nonneg pa] at aa
  rw [abs_of_nonneg pb] at bb
  rw [abs_of_nonneg (add_nonneg pa pb)] at ab
  have m : |a-b| = a+b-2*min a b := by
    rcases le_total a b with l|l
    · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
      ring
    rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  rw [m] at ba
  rw [electric_pair h,combined_pair,abs_le,abs_le]
  constructor <;> constructor <;> linarith

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
