/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.MorseCoordinate
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Square-root germs and parity (Q-37(b), claim 36 case 2, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "A multiple-well result", case 2:
at a minimum "its length has a nonzero square-root term from the approaching minimum ... Every
odd coefficient of `g` agrees there by equality of this length above the minimum, because the
other endpoint is analytic."

* `even_of_sqrt_germ`: if `G(−√t)` is analytic in `t` for small `t > 0`, then `G` is even
  near `0`. With `G = g₁ − g₂` this is "the odd coefficients agree"; with `G = g` it says an
  increasing Morse coordinate never has an analytic square-root germ (`not_sqrt_germ`).
* `odd_part_deriv`, `odd_part_of_deriv`: equality of odd parts of `g` is equality of even parts
  of `g'`.
* `morse_coordinate_min`: the Morse coordinate `b(g(u)) = b(x) + u²` at a nondegenerate minimum.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace PlasmaLean.Kinetic.ParityGerm

private theorem tendsto_sq_left : Tendsto (fun u : ℝ => u ^ 2) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
      (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    change 0 < u ^ 2
    nlinarith

/-- **Square-root germs force evenness.** -/
theorem even_of_sqrt_germ {G B : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) (hB : AnalyticAt ℝ B 0)
    (h : ∀ᶠ t in 𝓝[>] 0, G (-√t) = B t) : ∀ᶠ u in 𝓝 0, G (-u) = G u := by
  have hF : AnalyticAt ℝ (fun u => G u - B (u ^ 2)) 0 := by
    refine hG.sub ?_
    have h2 : AnalyticAt ℝ (fun u : ℝ => u ^ 2) 0 := analyticAt_id.pow 2
    exact hB.comp_of_eq h2 (by simp)
  have hleft : ∀ᶠ u in 𝓝[<] (0 : ℝ), G u - B (u ^ 2) = 0 := by
    filter_upwards [tendsto_sq_left.eventually h, self_mem_nhdsWithin] with u hu (hu0 : u < 0)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hu0, neg_neg] at hu
    rw [hu, sub_self]
  have hz : ∀ᶠ u in 𝓝 (0 : ℝ), G u - B (u ^ 2) = 0 :=
    hF.frequently_zero_iff_eventually_zero.mp
      (hleft.frequently.filter_mono (nhdsWithin_mono _ fun _ (hu : _ < 0) => hu.ne))
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [hz, hneg.eventually hz] with u h1 h2
  simp only [neg_sq] at h2
  linarith

/-- The derivative of a function even near `0` vanishes at `0`. -/
theorem deriv_zero_of_even {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G 0)
    (h : ∀ᶠ u in 𝓝 0, G (-u) = G u) : deriv G 0 = 0 := by
  have h1 : HasDerivAt (fun u => G (-u)) (-deriv G 0) 0 := by
    have hG' : HasDerivAt G (deriv G 0) (-0) := by rw [neg_zero]; exact hG.hasDerivAt
    have := hG'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun u => G (-u)) (deriv G 0) 0 :=
    hG.hasDerivAt.congr_of_eventuallyEq h
  have := h1.unique h2
  linarith

/-- An increasing coordinate has no analytic square-root germ. -/
theorem not_sqrt_germ {g B : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hd : 0 < deriv g 0)
    (hB : AnalyticAt ℝ B 0) : ¬∀ᶠ t in 𝓝[>] 0, g (-√t) = B t := fun h =>
  hd.ne' (deriv_zero_of_even hg.differentiableAt (even_of_sqrt_germ hg hB h))

/-- **Square-root germs force evenness**, the other branch. -/
theorem even_of_sqrt_germ_pos {G B : ℝ → ℝ} (hG : AnalyticAt ℝ G 0) (hB : AnalyticAt ℝ B 0)
    (h : ∀ᶠ t in 𝓝[>] 0, G (√t) = B t) : ∀ᶠ u in 𝓝 0, G (-u) = G u := by
  have hG' : AnalyticAt ℝ (fun u => G (-u)) 0 := hG.comp_of_eq analyticAt_id.neg (by simp)
  have := even_of_sqrt_germ hG' hB (h.mono fun t ht => by simpa only [neg_neg] using ht)
  filter_upwards [this] with u hu
  simp only [neg_neg] at hu
  exact hu.symm

/-- An increasing coordinate has no analytic square-root germ, on either branch. -/
theorem not_sqrt_germ_pos {g B : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hd : 0 < deriv g 0)
    (hB : AnalyticAt ℝ B 0) : ¬∀ᶠ t in 𝓝[>] 0, g (√t) = B t := fun h =>
  hd.ne' (deriv_zero_of_even hg.differentiableAt (even_of_sqrt_germ_pos hg hB h))

/-- Equal odd parts give equal even parts of the derivatives. -/
theorem odd_part_deriv {g₁ g₂ : ℝ → ℝ} (h₁ : AnalyticAt ℝ g₁ 0) (h₂ : AnalyticAt ℝ g₂ 0)
    (h : ∀ᶠ u in 𝓝 0, g₁ u - g₁ (-u) = g₂ u - g₂ (-u)) :
    ∀ᶠ u in 𝓝 0, deriv g₁ u + deriv g₁ (-u) = deriv g₂ u + deriv g₂ (-u) := by
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hd : ∀ {g : ℝ → ℝ}, AnalyticAt ℝ g 0 → ∀ᶠ u in 𝓝 (0 : ℝ),
      deriv (fun v => g v - g (-v)) u = deriv g u + deriv g (-u) := by
    intro g hg
    filter_upwards [hg.eventually_analyticAt, hneg.eventually hg.eventually_analyticAt]
      with u hu hu'
    have := hu.differentiableAt.hasDerivAt.sub
      ((hu'.differentiableAt.hasDerivAt).comp u (hasDerivAt_neg u))
    have e : (fun v => g v - g (-v)) = g - g ∘ Neg.neg := rfl
    rw [e, this.deriv]
    ring
  have hE : ∀ᶠ u in 𝓝 (0 : ℝ), deriv (fun v => g₁ v - g₁ (-v)) u =
      deriv (fun v => g₂ v - g₂ (-v)) u := by
    filter_upwards [h.eventually_nhds] with u hu
    exact Filter.EventuallyEq.deriv_eq hu
  filter_upwards [hd h₁, hd h₂, hE] with u e1 e2 e3
  rw [← e1, ← e2, e3]

/-- Equal even parts of the derivatives give equal odd parts. -/
theorem odd_part_of_deriv {g₁ g₂ : ℝ → ℝ} (h₁ : AnalyticAt ℝ g₁ 0) (h₂ : AnalyticAt ℝ g₂ 0)
    (h : ∀ᶠ u in 𝓝 0, deriv g₁ u + deriv g₁ (-u) = deriv g₂ u + deriv g₂ (-u)) :
    ∀ᶠ u in 𝓝 0, g₁ u - g₁ (-u) = g₂ u - g₂ (-u) := by
  set G : ℝ → ℝ := fun u => g₁ u - g₁ (-u) - (g₂ u - g₂ (-u)) with hGdef
  have hneg : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt G 0 u := by
    filter_upwards [h₁.eventually_analyticAt, hneg.eventually h₁.eventually_analyticAt,
      h₂.eventually_analyticAt, hneg.eventually h₂.eventually_analyticAt, h] with u a1 a2 a3 a4 hu
    have d1 := a1.differentiableAt.hasDerivAt.sub
      ((a2.differentiableAt.hasDerivAt).comp u (hasDerivAt_neg u))
    have d2 := a3.differentiableAt.hasDerivAt.sub
      ((a4.differentiableAt.hasDerivAt).comp u (hasDerivAt_neg u))
    have hz : deriv g₁ u - deriv g₁ (-u) * -1 - (deriv g₂ u - deriv g₂ (-u) * -1) = 0 := by
      linarith
    have := d1.sub d2
    rw [hz] at this
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  filter_upwards [Metric.ball_mem_nhds 0 hε] with u hu
  have hconst := (convex_ball (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (f' := fun _ => 0) (C := 0)
    (fun x hx => (hball x hx).hasDerivWithinAt) (fun x _ => by simp)
    (Metric.mem_ball_self hε) hu
  have hG0 : G 0 = 0 := by simp [hGdef]
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hG0] at hconst
  simp only [hGdef] at hconst
  linarith

/-- **The Morse coordinate at a nondegenerate minimum:** `b(g(u)) = b(x) + u²`. -/
theorem morse_coordinate_min {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (h1 : deriv b x = 0)
    (h2 : 0 < deriv (deriv b) x) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = x ∧ 0 < deriv g 0 ∧
      ∀ᶠ u in 𝓝 0, b (g u) = b x + u ^ 2 := by
  have hnb : AnalyticAt ℝ (fun s => -b s) x := hb.neg
  have hd1 : deriv (fun s => -b s) x = 0 := by rw [deriv.fun_neg, h1, neg_zero]
  have hd2 : deriv (deriv fun s => -b s) x < 0 := by
    have : deriv (fun s => -b s) = fun s => -deriv b s := funext fun s => deriv.fun_neg
    rw [this, deriv.fun_neg]; linarith
  obtain ⟨g, hga, hg0, hgd, hgb⟩ := MorseCoordinate.morse_coordinate hnb hd1 hd2
  refine ⟨g, hga, hg0, hgd, ?_⟩
  filter_upwards [hgb] with u hu
  linarith

end PlasmaLean.Kinetic.ParityGerm
