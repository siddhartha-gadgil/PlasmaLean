/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Profiles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Higher-order action comparison on a compact interior subinterval -/

@[expose] public section
namespace PlasmaLean.Circular.Clipped
open Set Filter MeasureTheory Real
open scoped Topology

private theorem bound {N L H G M K e a : ℝ} (ha : 0 < a) (hg : a ≤ G)
    (he : e ≠ 0) (hk : 0 ≤ K) (hl : |L| ≤ M) (hn : √H ≤ M)
    (hL : |N-L| ≤ K*|e|) (hG : |H-G| ≤ K*|e|) :
    |(N*√H-L*√G)/e| ≤ K*M + M*K*(√a)⁻¹ := by
  have hm := (abs_nonneg _).trans hl
  have hp := ha.trans_le hg
  have hs := sqrt_bound (a := H) hp.ne'
  rw [abs_of_pos hp] at hs
  have hi : (√G)⁻¹ ≤ (√a)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr ha) (sqrt_le_sqrt hg)
  rw [abs_div, div_le_iff₀ (abs_pos.mpr he)]
  calc
    _ = |(N-L)*√H + L*(√H-√G)| := by congr 1; ring
    _ ≤ |(N-L)*√H| + |L*(√H-√G)| := abs_add_le _ _
    _ ≤ K*|e| * M + M*(K*|e| * (√a)⁻¹) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact add_le_add (mul_le_mul hL hn (sqrt_nonneg _) (by positivity))
        (mul_le_mul hl (hs.trans (mul_le_mul hG hi (by positivity) (by positivity)))
          (abs_nonneg _) hm)
    _ = _ := by ring

private theorem interior_limit {N L H G : ℝ → ℝ} {g dL dG : ℝ} {j : ℕ}
    (hg : 0 < g)
    (hG : Tendsto G (𝓝[≠] 0) (𝓝 g)) (hH : Tendsto H (𝓝[≠] 0) (𝓝 g))
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 1))
    (hl : Tendsto (fun e => (N e-L e)/e^j) (𝓝[≠] 0) (𝓝 dL))
    (hd : Tendsto (fun e => (H e-G e)/e^j) (𝓝[≠] 0) (𝓝 dG)) :
    Tendsto (fun e => (N e*√(H e)-L e*√(G e))/e^j) (𝓝[≠] 0)
      (𝓝 (dL*√g+dG/(2*√g))) := by
  have h := (hl.mul hH.sqrt).add (hL.mul (hd.div (hH.sqrt.add hG.sqrt)
    (by positivity)))
  rw [one_mul, ← two_mul] at h
  apply h.congr'
  filter_upwards [hH.eventually (lt_mem_nhds hg), hG.eventually (lt_mem_nhds hg),
    self_mem_nhdsWithin] with e hp hq he
  have hne : e ≠ 0 := he
  have ht : √(H e) + √(G e) ≠ 0 := by positivity
  have heq : H e - G e = (√(H e)-√(G e))*(√(H e)+√(G e)) := by
    nlinarith [sq_sqrt hp.le, sq_sqrt hq.le]
  simp only [Pi.div_apply, heq]
  field_simp
  ring

/-- Dominated convergence for the order-j action difference away from
the two moving endpoints. -/
theorem Profiles.middle {θ : ℝ} {j : ℕ} {L N G H : ℝ → ℝ → ℝ}
    {dL dG : ℝ → ℝ} {M K : ℝ} (h : Profiles θ j L N G H dL dG M K)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ < θ) :
    Tendsto (fun e => ∫ t in (-θ+δ)..(θ-δ), (N e t * √(H e t) - L e t * √(G e t)) / e^j)
      (𝓝[≠] 0) (𝓝 (∫ t in (-θ+δ)..(θ-δ),
        dL t * √(cos t - cos θ) + dG t / (2 * √(cos t - cos θ)))) := by
  let a := (cos (θ-δ)-cos θ)/2
  have hθ := h.ht
  have hu : θ-δ ∈ Icc 0 π := ⟨by linarith, by linarith [hθ.2]⟩
  have ha : 0 < a := half_pos (sub_pos.mpr
    (strictAntiOn_cos hu (Ioo_subset_Icc_self hθ) (by linarith)))
  let J := Icc (-θ+δ) (θ-δ)
  have hJ : J ⊆ Ioo (-θ) θ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hB : J ⊆ Icc (-π) π := fun t ht =>
    ⟨by linarith [ht.1,hθ.2], by linarith [ht.2,hθ.2]⟩
  have margin (t : ℝ) (ht : t ∈ J) : 2*a ≤ cos t - cos θ := by
    have he : |t| ≤ θ-δ := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have hc := strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,he.trans hu.2⟩ hu he
    rw [cos_abs] at hc
    unfold a; linarith
  have hab : -θ+δ ≤ θ-δ := by linarith
  have incl : uIoc (-θ+δ) (θ-δ) ⊆ J := by
    rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => K*M + M*K*(√a)⁻¹)
  · filter_upwards [h.reg] with e he
    obtain ⟨hl,hn,hg,hh,_⟩ := he
    exact ((((hn.mul hh.sqrt).sub (hl.mul hg.sqrt)).div_const (e^j)).mono
      (incl.trans hB)).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [h.reg, (h.near a ha).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with e he he' hn
    apply Eventually.of_forall
    intro t ht
    have ht' := hB (incl ht)
    obtain ⟨hl,hh,hL,hG⟩ := he.2.2.2.2 t ht'
    have hg : a ≤ G e t := by linarith [margin t (incl ht), (abs_lt.mp (he' t ht').1).1]
    rw [Real.norm_eq_abs]
    exact bound ha hg (pow_ne_zero j (show e ≠ 0 from hn)) h.hk hl hh hL hG
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro t ht
    obtain ⟨hl,hL,hG⟩ := h.limits t (hJ (incl ht))
    have hg : Tendsto (fun e => G e t) (𝓝[≠] 0) (𝓝 (cos t-cos θ)) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [(h.near r hr).filter_mono nhdsWithin_le_nhds] with e he
      rw [Real.dist_eq]
      exact (he t (hB (incl ht))).1
    have hh : Tendsto (fun e => H e t) (𝓝[≠] 0) (𝓝 (cos t-cos θ)) := by
      have hp : Tendsto (fun e : ℝ => e^j) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [zero_pow h.hj.ne'] using
          (show Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow j
      have hsum := (hG.mul hp).add hg
      rw [mul_zero,zero_add] at hsum
      apply hsum.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      rw [div_mul_cancel₀ _ (pow_ne_zero j (show e ≠ 0 from he)), sub_add_cancel]
    exact interior_limit (by linarith [margin t (incl ht)]) hg hh hl hL hG

end PlasmaLean.Circular.Clipped
