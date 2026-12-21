/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

/-!
# Isolation from directional data

A sequence of other fixed points approaching the origin would determine a
limiting unit direction. Joint local Lipschitz control lets one compare
difference quotients on varying rays with that single direction.
-/

@[expose] public section
namespace PlasmaLean.Circular
open Topology Filter

/-- If no unit direction is fixed by the directional derivative, the origin
is isolated. No linearity or continuity of the supplied derivative is assumed. -/
theorem isolated_fixed_of_proper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → E} {K : NNReal} {D : E → E}
    (hl : ∀ᶠ v in 𝓝 ((0,0) : E × E), ‖f v.1 - f v.2‖ ≤ K * ‖v.1 - v.2‖)
    (hz : f 0 = 0) (hd : ∀ x, HasDerivAt (fun e : ℝ => f (e • x)) (D x) 0)
    (hne : ∀ x, D x = x → x = 0) : ∀ᶠ z in 𝓝 (0 : E), f z = z → z = 0 := by
  by_contra h
  have hc : (0 : E) ∈ closure {z | f z = z ∧ z ≠ 0} := by
    rw [mem_closure_iff_frequently]
    exact (not_eventually.mp h).mono fun z hz' => not_imp.mp hz'
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hc
  let v := fun n => ‖u n‖⁻¹ • u n
  have hv (n : ℕ) : v n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hu n).2
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  let r := fun n => ‖u (φ n)‖
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using (ht.comp hφ.tendsto_atTop).norm
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n => norm_ne_zero_iff.mpr (hu (φ n)).2⟩
  have hq : Tendsto (fun n => (r n)⁻¹ • f (r n • x)) atTop (𝓝 (D x)) := by
    simpa [Function.comp_def, hz] using (hd x).tendsto_slope_zero.comp hr'
  have ha : Tendsto (fun n => r n • x) atTop (𝓝 0) := by
    simpa using hr.smul (tendsto_const_nhds (x := x))
  have hl' := ((ht.comp hφ.tendsto_atTop).prodMk_nhds ha).eventually hl
  have hle : ‖x - D x‖ ≤ (K : ℝ) * ‖x - x‖ := by
    apply le_of_tendsto_of_tendsto (hlim.sub hq).norm
      ((hlim.sub (tendsto_const_nhds (x := x))).norm.const_mul (K : ℝ))
    filter_upwards [hl'] with n hn
    change ‖f (u (φ n)) - f (r n • x)‖ ≤ (K : ℝ) * ‖u (φ n) - r n • x‖ at hn
    rw [(hu (φ n)).1] at hn
    change ‖(r n)⁻¹ • u (φ n) - (r n)⁻¹ • f (r n • x)‖ ≤
      (K : ℝ) * ‖(r n)⁻¹ • u (φ n) - x‖
    have he : (r n)⁻¹ • (u (φ n) - r n • x) = (r n)⁻¹ • u (φ n) - x := by
      rw [smul_sub, inv_smul_smul₀ (norm_ne_zero_iff.mpr (hu (φ n)).2)]
    rw [← smul_sub, ← he, norm_smul, norm_smul, mul_left_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hfix : D x = x := by exact (show x = D x by simpa [sub_eq_zero] using hle).symm
  rw [hne x hfix] at hx
  simp at hx

/-- Plane version for the field-line return map. -/
theorem isolated_fixed {f : ℝ × ℝ → ℝ × ℝ} {K : NNReal} {D : ℝ × ℝ → ℝ × ℝ}
    (hl : ∀ᶠ v in 𝓝 ((0,0) : (ℝ × ℝ) × (ℝ × ℝ)), ‖f v.1 - f v.2‖ ≤ K * ‖v.1 - v.2‖)
    (hz : f 0 = 0) (hd : ∀ x, HasDerivAt (fun e : ℝ => f (e • x)) (D x) 0)
    (hne : ∀ x, D x = x → x = 0) : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), f z = z → z = 0 :=
  isolated_fixed_of_proper hl hz hd hne

end PlasmaLean.Circular
