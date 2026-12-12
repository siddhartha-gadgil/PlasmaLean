/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.KelvinTransform
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Taylor

/-!
# The multipole expansion of an exterior harmonic function in ℝ³

Part of Q-40 (N-219), the first step of the period-rigidity note §10. A function `v` harmonic
outside a ball with `|v x| ≤ C ‖x‖⁻²` has a convergent expansion
`v x = Σ_k p_k(x) / ‖x‖^(2k+1)` for large `‖x‖`, where `p_k(x) = p k (x, …, x)` is a harmonic
homogeneous polynomial of degree `k` and `p_0 = 0`.

Proof: the Kelvin transform `K v` is harmonic on a punctured ball (`harmonicAt_kelvin`) and
`O(‖y‖)` at the origin, so it extends by `0` to a harmonic function there
(`harmonicOnNhd_ball_of_punctured_radius`); that function is analytic (TauCeti), its
homogeneous Taylor terms are harmonic (`HasFPowerSeriesAt.harmonicAt_apply`), and `K` is an
involution (`kelvin_kelvin`).

* `norm_inv`, `inv_inv`, `kelvin_kelvin`: `‖I y‖ = ‖y‖⁻¹`, `I ∘ I = id`, `K (K v) = v` off `0`.
* `exists_harmonicAt_zero_kelvin`: the removable extension of the Kelvin transform.
* `exterior_expansion`: **the multipole expansion** (note eq. (10)).
-/

open Set Metric InnerProductSpace Filter Topology
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Potential

theorem norm_inv (y : E3) : ‖inv y‖ = ‖y‖⁻¹ := by
  have := EuclideanGeometry.dist_inversion_center (0 : E3) y 1
  simpa [inv, dist_zero_right] using this

theorem inv_inv_eq (y : E3) : inv (inv y) = y :=
  EuclideanGeometry.inversion_inversion (0 : E3) one_ne_zero y

theorem inv_apply_ne_zero {y : E3} (hy : y ≠ 0) : inv y ≠ 0 := by
  intro h
  have := norm_inv y
  rw [h, norm_zero] at this
  exact (_root_.inv_ne_zero (norm_ne_zero_iff.mpr hy)) this.symm

/-- The Kelvin transform is an involution off the origin. -/
theorem kelvin_kelvin (v : E3 → ℝ) {y : E3} (hy : y ≠ 0) : kelvin (kelvin v) y = v y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  simp only [kelvin, inv_inv_eq, norm_inv]
  rw [Real.inv_rpow hn.le, Real.rpow_neg_one, _root_.inv_inv, ← mul_assoc,
    inv_mul_cancel₀ hn.ne', one_mul]

/-- The Kelvin transform of a function decaying like `‖x‖⁻²` is `O(‖y‖)`. -/
theorem abs_kelvin_le {v : E3 → ℝ} {R C : ℝ}
    (hdec : ∀ x : E3, R < ‖x‖ → |v x| ≤ C * ‖x‖ ^ (-2 : ℝ)) {y : E3} (hy : y ≠ 0)
    (hyR : R < ‖y‖⁻¹) : |kelvin v y| ≤ C * ‖y‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h := hdec (inv y) (by rwa [norm_inv])
  rw [norm_inv, Real.inv_rpow hn.le, Real.rpow_neg hn.le, _root_.inv_inv] at h
  rw [kelvin, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_neg_one]
  calc ‖y‖⁻¹ * |v (inv y)| ≤ ‖y‖⁻¹ * (C * ‖y‖ ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
    _ = C * ‖y‖ := by
        rw [Real.rpow_two]
        field_simp

/-- **Removable extension of the Kelvin transform.** If `v` is harmonic outside the ball of
radius `R` and `|v x| ≤ C ‖x‖⁻²` there, then `K v`, set to `0` at the origin, is harmonic on the
ball of radius `R⁻¹`. -/
theorem harmonicOnNhd_update_kelvin {v : E3 → ℝ} {R C : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v {x | R < ‖x‖})
    (hdec : ∀ x : E3, R < ‖x‖ → |v x| ≤ C * ‖x‖ ^ (-2 : ℝ)) :
    HarmonicOnNhd (Function.update (kelvin v) 0 0) (ball 0 R⁻¹) := by
  set u := Function.update (kelvin v) 0 0 with hu
  have hS : IsOpen {x : E3 | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hinS : ∀ y : E3, y ≠ 0 → ‖y‖ < R⁻¹ → inv y ∈ {x : E3 | R < ‖x‖} := fun y hy h => by
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    change R < ‖inv y‖
    rw [norm_inv]
    exact (lt_inv_comm₀ hR hn).mpr h
  -- harmonic off the origin
  have hpunct : ∀ y : E3, y ≠ 0 → ‖y‖ < R⁻¹ → HarmonicAt u y := fun y hy h => by
    have hk := harmonicAt_kelvin hS hv hy (hinS y hy h)
    refine (harmonicAt_congr_nhds ?_).mp hk
    filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({0}ᶜ : Set E3) from hy)]
      with z hz
    rw [hu, Function.update_of_ne hz]
  -- continuity at the origin
  have hcont0 : ContinuousAt u 0 := by
    have hlim : Tendsto (fun y : E3 => C * ‖y‖) (𝓝 0) (𝓝 0) := by
      have := (tendsto_const_nhds (x := C)).mul (continuous_norm.tendsto' (0 : E3) 0 norm_zero)
      simpa using this
    change Tendsto u (𝓝 0) (𝓝 (u 0))
    rw [hu, Function.update_self]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [ball_mem_nhds (0 : E3) (inv_pos.mpr hR)] with y hy
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [Function.update_of_ne hy0, Real.norm_eq_abs]
      have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      exact abs_kelvin_le hdec hy0 ((lt_inv_comm₀ hn hR).mp (mem_ball_zero_iff.mp hy))
  intro y hy
  have hyR := mem_ball_zero_iff.mp hy
  obtain ⟨r, hyr, hrR⟩ := exists_between hyR
  have hr : 0 < r := (norm_nonneg y).trans_lt hyr
  have hball : HarmonicOnNhd u (ball 0 r) := by
    refine harmonicOnNhd_ball_of_punctured_radius hr
      (fun z hz => hpunct z hz.2 ((mem_ball_zero_iff.mp hz.1).trans hrR)) ?_
    intro z hz
    have hzR : ‖z‖ < R⁻¹ := (mem_closedBall_zero_iff.mp hz).trans_lt hrR
    by_cases hz0 : z = 0
    · subst hz0; exact hcont0.continuousWithinAt
    · exact (hpunct z hz0 hzR).1.continuousAt.continuousWithinAt
  exact hball y (mem_ball_zero_iff.mpr hyr)

/-- **The multipole expansion of an exterior harmonic function** (note §10, eq. (10)). If `v` is
harmonic outside the ball of radius `R > 0` and `|v x| ≤ C ‖x‖⁻²` there, there are a formal
power series `p` with `p 0 = 0`, whose homogeneous terms `x ↦ p k (x, …, x)` are harmonic on all
of ℝ³, and a radius `ρ`, such that for `‖x‖ > ρ`
`v x = Σ_k ‖x‖^(-(2k+1)) p k (x, …, x)`. -/
theorem exterior_expansion {v : E3 → ℝ} {R C : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v {x | R < ‖x‖})
    (hdec : ∀ x : E3, R < ‖x‖ → |v x| ≤ C * ‖x‖ ^ (-2 : ℝ)) :
    ∃ (p : FormalMultilinearSeries ℝ E3 ℝ) (ρ : ℝ), 0 < ρ ∧ p 0 = 0 ∧
      (∀ k z, HarmonicAt (fun y : E3 => p k fun _ => y) z) ∧
      ∀ x : E3, ρ < ‖x‖ →
        HasSum (fun k : ℕ => ‖x‖ ^ (-(2 * (k : ℝ) + 1)) * p k fun _ => x) (v x) := by
  set u := Function.update (kelvin v) 0 0 with hu
  have hH := harmonicOnNhd_update_kelvin hR hv hdec
  have h0 : HarmonicAt u 0 := hH 0 (mem_ball_self (inv_pos.mpr hR))
  obtain ⟨p, r, hp⟩ := h0.analyticAt
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  refine ⟨p, max R (s : ℝ)⁻¹, lt_max_of_lt_left hR, ?_, ?_, ?_⟩
  · ext m
    rw [hp.coeff_zero, hu, Function.update_self]
    rfl
  · exact fun k z => hp.hasFPowerSeriesAt.harmonicAt_apply h0 k z
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      exact absurd hx (not_lt.mpr (le_max_of_le_left hR.le))
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxs : ‖inv x‖ < s := by
      rw [norm_inv]
      exact (inv_lt_comm₀ hn hs0').mpr ((le_max_right R _).trans_lt hx)
    have hmem : inv x ∈ Metric.eball (0 : E3) r := by
      rw [mem_eball_zero_iff]
      refine lt_trans ?_ hsr
      rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
      exact hxs
    have hsum := hp.hasSum hmem
    rw [zero_add, hu, Function.update_of_ne (inv_apply_ne_zero hx0)] at hsum
    have hv' : v x = ‖x‖ ^ (-1 : ℝ) * kelvin v (inv x) := by
      rw [← kelvin_kelvin v hx0]; rfl
    rw [hv']
    convert hsum.mul_left (‖x‖ ^ (-1 : ℝ)) using 1
    funext k
    rw [inv_eq, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hn.le,
      ← Real.rpow_add hn]
    congr 2
    ring

end PlasmaLean.Potential
