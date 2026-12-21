/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.CollarEstimate
public import PlasmaLean.Theory.Circular.Interior
public import PlasmaLean.Theory.Circular.TwoCollars

/-! # Comparing actions through the first differing order of two profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set MeasureTheory Real Filter
open scoped Topology
variable {θ M K : ℝ} {j : ℕ} {L N G H : ℝ → ℝ → ℝ} {dL dG : ℝ → ℝ}

theorem Profiles.outer (h : Profiles θ j L N G H dL dG M K)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ < π-θ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, θ+δ ≤ |t| →
      (N e t * √(H e t) - L e t * √(G e t)) / e^j = 0 := by
  have ha : θ+δ ∈ Icc 0 π := ⟨by linarith [h.ht.1],by linarith⟩
  have hc := strictAntiOn_cos ⟨h.ht.1.le,h.ht.2.le⟩ ha (by linarith)
  let r := (cos θ - cos (θ+δ))/2
  have hr : 0 < r := by unfold r; linarith
  have small : ∀ᶠ e in 𝓝 (0:ℝ), K*|e^j| < r := by
    have c : Continuous (fun e : ℝ => K*|e^j|) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa [zero_pow h.hj.ne'] using hr))
  filter_upwards [h.reg,(small.and (h.near r hr)).filter_mono nhdsWithin_le_nhds]
    with e he hsmall t ht hm
  have ht' := antitoneOn_cos ha ⟨abs_nonneg t,abs_le.mpr ht⟩ hm
  rw [cos_abs] at ht'
  have hg := (abs_lt.mp (hsmall.2 t ht).1).2
  have hg' := (abs_le.mp (he.2.2.2.2 t ht).2.2.2).2.trans_lt hsmall.1
  have ng : G e t ≤ 0 := by unfold r at *; linarith
  have nh : H e t ≤ 0 := by unfold r at *; linarith
  simp [sqrt_eq_zero_of_nonpos ng,sqrt_eq_zero_of_nonpos nh]

private theorem integrals (h : Profiles θ j L N G H dL dG M K) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ),
      IntervalIntegrable (fun t => N e t * √(H e t)) volume (-π) π ∧
      IntervalIntegrable (fun t => L e t * √(G e t)) volume (-π) π := by
  filter_upwards [h.reg] with e he
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos] : -π ≤ π),
      intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos] : -π ≤ π)]
  exact ⟨(he.2.1.mul he.2.2.2.1.sqrt).integrableOn_compact isCompact_Icc,
    (he.1.mul he.2.2.1.sqrt).integrableOn_compact isCompact_Icc⟩


/-- The coefficient of the difference of two full actions. No derivatives
of either action, nor differentiable parametrizations of the roots, enter. -/
theorem Profiles.compare (h : Profiles θ j L N G H dL dG M K)
    (hi : IntervalIntegrable (fun t =>
      dL t * √(cos t - cos θ) + dG t / (2 * √(cos t - cos θ))) volume (-θ) θ) :
    Tendsto (fun e => ((∫ t in -π..π, N e t * √(H e t)) -
      (∫ t in -π..π, L e t * √(G e t))) / e^j) (𝓝[≠] 0)
      (𝓝 (∫ t in -θ..θ, dL t * √(cos t - cos θ) + dG t / (2 * √(cos t - cos θ)))) := by
  have ii := integrals h
  have full := two_collars (F := fun e t => (N e t * √(H e t) - L e t * √(G e t)) / e^j)
    h.ht (ii.mono fun e he => (he.1.sub he.2).div_const _) hi h.middle h.outer h.tails
  apply full.congr'
  filter_upwards [ii] with e he
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub he.1 he.2]

end PlasmaLean.Circular.Clipped
