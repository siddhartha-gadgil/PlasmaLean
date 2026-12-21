/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Differentiating a clipped one-pass action on a fixed bracket -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set MeasureTheory Filter Real
open scoped Topology

/-- Anchoring the denominator at the unperturbed value allows the
perturbed radicand to cross zero. -/
theorem sqrt_bound {a b : ℝ} (hb : b ≠ 0) :
    |√a - √b| ≤ |a-b| * (√|b|)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hb))]
  rcases lt_or_gt_of_ne hb with h | h
  · rw [sqrt_eq_zero_of_nonpos h.le, sub_zero, abs_of_nonneg (sqrt_nonneg _),
      abs_of_neg h]
    rcases le_total a 0 with h' | h'
    · rw [sqrt_eq_zero_of_nonpos h', zero_mul]
      exact abs_nonneg _
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)]
      nlinarith [sq_sqrt h',sq_sqrt (by linarith : 0 ≤ -b),sq_nonneg (√a - √(-b))]
  · rw [abs_of_pos h]
    rcases le_total a 0 with h' | h'
    · rw [sqrt_eq_zero_of_nonpos h', zero_sub, abs_neg, abs_of_nonneg (sqrt_nonneg _),
        abs_of_nonpos (by linarith : a-b ≤ 0)]
      nlinarith [sq_sqrt h.le]
    · have eq : a-b = (√a - √b)*(√a+√b) := by nlinarith [sq_sqrt h',sq_sqrt h.le]
      rw [eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a+√b)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (abs_nonneg _)


/-- Explicit majorant for the difference quotient. Only the field and
length density at zero need global size bounds. -/
theorem slope_bound {a b r s e M N K : ℝ} (hb : b ≠ 0)
    (he : e ≠ 0) (he' : |e| ≤ 1) (hK : 0 ≤ K)
    (hM : |s| ≤ M) (hN : √b ≤ N) (ha : |a-b| ≤ K * |e|) (hr : |r-s| ≤ K * |e|) :
    |(r*√a - s*√b)/e| ≤ (M+K)*K*(√|b|)⁻¹ + K*N := by
  have hc : |r| ≤ M + K := by
    have hh : K * |e| ≤ K := mul_le_of_le_one_right hK he'
    linarith [abs_sub_abs_le_abs_sub r s]
  rw [abs_div, div_le_iff₀ (abs_pos.mpr he)]
  calc
    _ = |r*(√a-√b) + (r-s)*√b| := by congr 1; ring
    _ ≤ |r*(√a-√b)| + |(r-s)*√b| := abs_add_le _ _
    _ ≤ (M+K)*(K*|e| *(√|b|)⁻¹) + (K*|e|)*N := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg b)]
      have hh := (sqrt_bound hb).trans (mul_le_mul_of_nonneg_right ha (by positivity))
      exact add_le_add (mul_le_mul hc hh (abs_nonneg _) ((abs_nonneg _).trans hc))
        (mul_le_mul hr hN (sqrt_nonneg _) (by positivity))
    _ = _ := by ring

/-- First variation on a fixed interval with moving, possibly multiple
accessible regions. A simple-root assumption is unnecessary when the
reciprocal square-root gap is integrable and the zero set has measure zero. -/
theorem action_deriv {T B K : ℝ} {S L : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (reg : ∀ᶠ e : ℝ in 𝓝 0, ContinuousOn (S e) (Icc (-T) T) ∧
      ContinuousOn (L e) (Icc (-T) T) ∧ ∀ t ∈ Icc (-T) T,
        |S e t - S 0 t| ≤ K * |e| ∧ |L e t - L 0 t| ≤ K * |e|)
    (gap : ∀ᵐ t ∂volume.restrict (Icc (-T) T), B - S 0 t ≠ 0)
    (ig : IntervalIntegrable (fun t => (√|B - S 0 t|)⁻¹) volume (-T) T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc (-T) T),
      HasDerivAt (fun e => L e t * √(B - S e t)) (D t) 0) :
    HasDerivAt (fun e => ∫ t in -T..T, L e t * √(B - S e t)) (∫ t in -T..T, D t) 0 := by
  have hl : -T ≤ T := by linarith
  let f := fun e t => L e t * √(B - S e t)
  let g := fun e t => (f e t - f 0 t)/e
  let μ := volume.restrict (Icc (-T) T)
  have c : ∀ᶠ e : ℝ in 𝓝 0, ContinuousOn (f e) (Icc (-T) T) :=
    reg.mono fun _ h => h.2.1.mul ((continuousOn_const.sub h.1).sqrt)
  have c0 := c.self_of_nhds
  have base := reg.self_of_nhds
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn base.2.1
  have cp : ContinuousOn (fun t => √(B - S 0 t)) (Icc (-T) T) :=
    (continuousOn_const.sub base.1).sqrt
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  let bound := fun t => (M+K)*K*(√|B - S 0 t|)⁻¹ + K*N
  have ib : Integrable bound μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp
      ((ig.const_mul ((M+K)*K)).add intervalIntegrable_const)
  have cm := c.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have mg : ∀ᶠ e in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (g e) μ :=
    cm.mono fun e h => ((h.sub c0).div_const e).aestronglyMeasurable measurableSet_Icc
  have hb : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ᵐ t ∂μ, ‖g e t‖ ≤ bound t := by
    filter_upwards [reg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)] with e he hn he'
    filter_upwards [gap,ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [Real.norm_eq_abs]
    have ha : |B - S e t - (B - S 0 t)| ≤ K * |e| := by
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact (he.2.2 t hm).1
    apply slope_bound ht hn _ hK _ _ ha (he.2.2 t hm).2
    · exact (show |e| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using he').le
    · simpa [Real.norm_eq_abs] using hM t hm
    · exact (le_abs_self _).trans (hN t hm)
  have lim : ∀ᵐ t ∂μ, Tendsto (fun e => g e t) (𝓝[≠] 0) (𝓝 (D t)) := by
    filter_upwards [hd] with t h
    apply h.tendsto_slope.congr'
    filter_upwards with e
    simp only [slope_def_field,sub_zero,g,f]
  have h := tendsto_integral_filter_of_dominated_convergence bound mg hb ib lim
  rw [hasDerivAt_iff_tendsto_slope,intervalIntegral.integral_of_le hl,← integral_Icc_eq_integral_Ioc]
  apply h.congr'
  filter_upwards [cm] with e he
  simp only [slope_def_field, sub_zero, intervalIntegral.integral_of_le hl,
    ← integral_Icc_eq_integral_Ioc, g, integral_div]
  rw [integral_sub (show Integrable (f e) μ from he.integrableOn_compact isCompact_Icc)
    (show Integrable (f 0) μ from c0.integrableOn_compact isCompact_Icc)]

end PlasmaLean.Circular.Clipped
