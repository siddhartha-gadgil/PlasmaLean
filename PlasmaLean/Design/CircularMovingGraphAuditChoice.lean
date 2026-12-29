/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularGapPencil
public import PlasmaLean.Design.CircularGapThreeMatch
public import PlasmaLean.Design.CircularCoincidentDrift
public import PlasmaLean.Design.CircularBridgeSelection

/-! # Both period selections in the original secant bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open CoilControl
open scoped NNReal ENNReal

namespace ReferenceAudit


/-- Linear control and density-one choice on the same measurable set. -/
theorem zero_period {a γ R : ℝ} {F : ℝ → ℂ → ℂ}
    (p : PeriodFamily a γ R F) (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
      Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ t ∈ T, ∃ y ∈ patch a γ R, Irrational y ∧ (F y t).re = 0 ∧ |y-a| < C*t := by
  obtain ⟨C,h,d⟩ := p.zero_drift hp ha
  exact ⟨C,h,select_period hp hg ha p (P:=fun t y => |y-a| < C*t) d⟩

/-- Both signs of the small increments with the original bounds on
the two sets of secant slopes. -/
theorem choice {η γ δ a b m M : ℝ} {B : ℝ × ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pm : 0 < m) (le : m ≤ M) (pg : 0 < γ)
    (small : γ ≤ min η 1 * (m/M) / 16384) (pd : 0 < δ)
    (zero : B (a,b) = 0)
    (row : ∀ y ∈ threeWindow γ δ b, SlopeBounds m M (fun x => -B (x,y)) (threeWindow γ δ a))
    (col : ∀ x ∈ threeWindow γ δ a, SlopeBounds m M (fun y => B (x,y)) (threeWindow γ δ b)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y) := by
  have pM := pm.trans_le le
  have u : m/M ≤ 1 := (div_le_one pM).mpr le
  let k : ℝ≥0 := ⟨1-m/M, sub_nonneg.mpr u⟩
  have hk : (k:ℝ) < 1 := sub_lt_self _ (div_pos pm pM)
  have e : 1-(k:ℝ) = m/M := sub_sub_cancel _ _
  have low : 1-(k:ℝ) ≤ M⁻¹*m := by rw [e,div_eq_mul_inv,mul_comm]
  have high : M⁻¹*M ≤ 1+(k:ℝ) := by rw [inv_mul_cancel₀ pM.ne']; exact le_add_of_nonneg_right k.2
  refine three_match (A:=M⁻¹) (k:=k) hp ha hb pg ?_ pd (by positivity)
    (by exact_mod_cast hk) zero ?_ ?_
  · rw [e]
    calc
      _ ≤ 8192 * (2/(m/M)) * (min η 1 * (m/M) / 16384) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by field_simp; ring
  · intro y hy
    simpa only [mul_neg] using (row y hy).normalize (inv_pos.mpr pM) low high
  · exact fun x hx => (col x hx).normalize (inv_pos.mpr pM) low high

/-- The equal winding case, and the oriented ratio in either order. -/
theorem slope {l L m M ω η b e : ℝ} {H V : ℝ × ℝ → ℝ → ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)
    (pl : 0 < l) (pL : 0 < L) (pm : 0 < m) (pM : 0 < M)
    (k : TiltGraph.Curvature X Y m M) :
    (η - ω = 0 → e - b = 0) ∧
    (η - ω ≠ 0 → (e-b)/(η-ω) ∈ Icc (1/(M*L^2)) (1/(m*l^2))) := by
  constructor
  · intro h
    have a := (X.quadratic Y pl pm pM k).1
    rw [h,mul_zero] at a
    by_contra t
    exact (not_lt_of_ge a) (by positivity)
  · intro h
    rcases lt_or_gt_of_ne (sub_ne_zero.mp h) with j|j
    · rw [← neg_div_neg_eq (e-b) (η-ω),neg_sub,neg_sub]
      obtain ⟨a,c⟩ := Y.slope X pl pL pm pM k.flip j
      exact ⟨(le_div_iff₀ (sub_pos.mpr j)).mpr a,(div_le_iff₀ (sub_pos.mpr j)).mpr c⟩
    · obtain ⟨a,c⟩ := X.slope Y pl pL pm pM k j
      exact ⟨(le_div_iff₀ (sub_pos.mpr j)).mpr a,(div_le_iff₀ (sub_pos.mpr j)).mpr c⟩

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
