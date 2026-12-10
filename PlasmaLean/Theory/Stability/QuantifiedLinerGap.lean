/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # A maximum standoff from a Diophantine interface flow

The series are squared Fourier norms of the **nonconstant** surface modes.
The transfer from physical traces to these norms uses the normal extension
and conjugacy constants of the particular sheet. -/

public section
noncomputable section

namespace PlasmaLean.Stability.QuantifiedLinerGap

open scoped RealInnerProductSpace

/-- Cancel the directional frequency in one nonzero mode. Here `w = ⟨k⟩`,
`d = Ω·k`, and `x` is its nonnegative squared Fourier amplitude. -/
theorem small_divisor_mode {w d x γ τ : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hγ : 0 ≤ γ)
    (hfreq : γ * w ^ (-τ) ≤ |d|) :
    γ ^ 2 * (x * w ^ (-2 * (τ + 1))) ≤ x * d ^ 2 / w ^ 2 := by
  have h2 := mul_self_le_mul_self (mul_nonneg hγ (Real.rpow_nonneg hw.le _)) hfreq
  have hpow : w ^ (-2 * (τ + 1)) = (w ^ (-τ)) ^ 2 / w ^ 2 := by
    rw [← Real.rpow_two (w ^ (-τ)), ← Real.rpow_mul hw.le, ← Real.rpow_two w,
      ← Real.rpow_sub hw]
    congr 1
    ring
  rw [hpow]
  rw [← sq (γ * w ^ (-τ)), ← sq |d|, sq_abs] at h2
  have h := mul_le_mul_of_nonneg_left h2 (div_nonneg hx (sq_nonneg w))
  convert h using 1 <;> ring

/-- Sum over every nonconstant mode. The left side is γ² times the weak
Sobolev norm squared, and the right is the H⁻¹ transport norm squared. -/
theorem small_divisor_series {ι : Type*} (x w d : ι → ℝ) {γ τ : ℝ}
    (hw : ∀ k, 0 < w k) (hx : ∀ k, 0 ≤ x k) (hγ : 0 ≤ γ)
    (hfreq : ∀ k, γ * w k ^ (-τ) ≤ |d k|)
    (sl : Summable (fun k => x k * w k ^ (-2 * (τ + 1))))
    (sd : Summable (fun k => x k * d k ^ 2 / w k ^ 2)) :
    γ ^ 2 * (∑' k, x k * w k ^ (-2 * (τ + 1))) ≤ ∑' k, x k * d k ^ 2 / w k ^ 2 := by
  rw [← tsum_mul_left]
  exact (sl.mul_left _).tsum_le_tsum (fun k => small_divisor_mode (hw k) (hx k) hγ (hfreq k)) sd

/-- Hölder interpolation for two summable power spectra with nonnegative
entries, including vanishing coefficients. -/
theorem spectrum_interpolate {ι : Type*} (low high : ι → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hl : ∀ k, 0 ≤ low k) (hh : ∀ k, 0 ≤ high k)
    (sl : Summable low) (sh : Summable high) :
    (∑' k, low k ^ θ * high k ^ (1 - θ)) ≤
      (∑' k, low k) ^ θ * (∑' k, high k) ^ (1 - θ) := by
  have hc : 0 < 1 - θ := by linarith
  have hcon : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    apply Real.holderConjugate_iff.mpr
    exact ⟨(lt_div_iff₀ hθ).mpr (by linarith), by simp⟩
  have hlpow (k : ι) : (low k ^ θ) ^ (1 / θ) = low k := by
    rw [← Real.rpow_mul (hl k), mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hhpow (k : ι) : (high k ^ (1 - θ)) ^ (1 / (1 - θ)) = high k := by
    rw [← Real.rpow_mul (hh k), mul_one_div_cancel hc.ne', Real.rpow_one]
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hcon
    (fun k => Real.rpow_nonneg (hl k) θ) (fun k => Real.rpow_nonneg (hh k) (1 - θ))
    (by simpa only [hlpow] using sl) (by simpa only [hhpow] using sh)
  simpa only [hlpow, hhpow, one_div_one_div] using h

/-- Fourier interpolation between H^(-(τ+1)) and H^(1/2) into L².
With `θ * (2*τ+3)=1` the bracket powers cancel exactly. -/
theorem fourier_interpolate {ι : Type*} (x w : ι → ℝ) {τ θ : ℝ}
    (hx : ∀ k, 0 ≤ x k) (hw : ∀ k, 0 < w k) (hθ : 0 < θ) (hθ' : θ < 1)
    (hexp : θ * (2 * τ + 3) = 1)
    (sl : Summable (fun k => x k * w k ^ (-2 * (τ + 1))))
    (sh : Summable (fun k => x k * w k)) :
    (∑' k, x k) ≤ (∑' k, x k * w k ^ (-2 * (τ + 1))) ^ θ *
      (∑' k, x k * w k) ^ (1 - θ) := by
  have h := spectrum_interpolate _ _ hθ hθ'
    (fun k => mul_nonneg (hx k) (Real.rpow_nonneg (hw k).le _))
    (fun k => mul_nonneg (hx k) (hw k).le) sl sh
  refine le_trans (le_of_eq (tsum_congr fun k => ?_)) h
  change x k = (x k * w k ^ (-2 * (τ + 1))) ^ θ * (x k * w k) ^ (1 - θ)
  rw [Real.mul_rpow (hx k) (Real.rpow_nonneg (hw k).le _),
    Real.mul_rpow (hx k) (hw k).le, ← Real.rpow_mul (hw k).le]
  have hxprod : x k ^ θ * x k ^ (1 - θ) = x k := by
    rw [← Real.rpow_add_of_nonneg (hx k) hθ.le (by linarith : 0 ≤ 1 - θ)]
    simp
  have hwprod : w k ^ (-2 * (τ + 1) * θ) * w k ^ (1 - θ) = 1 := by
    rw [← Real.rpow_add (hw k), show -2 * (τ + 1) * θ + (1 - θ) = 0 by linarith [hexp],
      Real.rpow_zero]
  calc
    x k = (x k ^ θ * x k ^ (1 - θ)) *
        (w k ^ (-2 * (τ + 1) * θ) * w k ^ (1 - θ)) := by rw [hxprod, hwprod, mul_one]
    _ = _ := by ring

/-- Solve the interpolation tolerance for the geometric standoff. The
positive constants are A = √ρmax (Uhalf J)^(1-θ), D = 3 Uone M / γ. -/
theorem radius_of_standoff {A D r θ gap : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hr : 0 ≤ r) (hθ : 0 < θ)
    (hgap : gap ≤ ((r / A) ^ (1 / θ) / D) ^ 2) :
    A * (D * Real.sqrt gap) ^ θ ≤ r := by
  have hs := Real.sqrt_le_sqrt hgap
  rw [Real.sqrt_sq (by positivity)] at hs
  have hd : D * Real.sqrt gap ≤ (r / A) ^ (1 / θ) := by
    simpa [mul_comm] using (le_div_iff₀ hD).mp hs
  have hp := Real.rpow_le_rpow (show 0 ≤ D * Real.sqrt gap by positivity) hd hθ.le
  rw [← Real.rpow_mul (div_nonneg hr hA.le), one_div_mul_cancel hθ.ne', Real.rpow_one] at hp
  simpa [mul_comm] using (le_div_iff₀ hA).mp hp

/-- A bounded quadratic form changes by at most twice its operator norm
times displacement distance on the closed unit ball. -/
theorem quadratic_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {v u : H} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    |⟪T v, v⟫ - ⟪T u, u⟫| ≤ 2 * ‖T‖ * ‖v - u‖ := by
  have hid : ⟪T v, v⟫ - ⟪T u, u⟫ = ⟪T (v - u), v⟫ + ⟪T u, v - u⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  calc
    _ ≤ ‖T (v - u)‖ * ‖v‖ + ‖T u‖ * ‖v - u‖ := by
      rw [hid]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ (‖T‖ * ‖v - u‖) * 1 + (‖T‖ * 1) * ‖v - u‖ := by
      gcongr
      · exact T.le_opNorm _
      · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    _ = _ := by ring

/-- Energy per unit trace for a physical displacement and its orthogonal
projection onto the invariant density line. The Pythagorean hypothesis
allows a conservative upper bound r on the residual norm. -/
theorem energy_near_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {v u : H} {m B r energy : ℝ} (hm : 0 < m)
    (hv : ‖v‖ = 1) (hu : ‖u‖ ≤ 1) (hres : ‖v - u‖ ≤ r)
    (hpyth : 1 ≤ ‖u‖ ^ 2 + r ^ 2) (hr : r ≤ 1 / 2)
    (hB : ‖T‖ ≤ B) (hsmall : 8 * B * r ≤ m)
    (hline : m * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) (hlower : ⟪T v, v⟫ ≤ energy) :
    m / 2 ≤ energy := by
  have h0 := (norm_nonneg (v - u)).trans hres
  have hd := (neg_le_of_abs_le (quadratic_difference T hv.le hu))
  have hB0 := (norm_nonneg T).trans hB
  have hb : 2 * ‖T‖ * ‖v - u‖ ≤ 2 * B * r := by gcongr
  have hr2 : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  have hu2 : (3 : ℝ)/4 ≤ ‖u‖ ^ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_left hu2 hm.le]

/-- If only low-energy trials need the Sobolev distance estimate, the
standoff criterion still gives an unconditional floor for the given unit
trace. Here u is its orthogonal projection onto the invariant line. -/
theorem trace_floor_of_standoff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {v u : H} {m B r energy A D θ gap : ℝ}
    (hm : 0 < m) (hv : ‖v‖ = 1) (hu : ‖u‖ ≤ 1)
    (hpyth : 1 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2) (hB : ‖T‖ ≤ B)
    (hline : m * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) (hlower : ⟪T v, v⟫ ≤ energy)
    (hA : 0 < A) (hD : 0 < D) (hθ : 0 < θ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hsmall : 8 * B * r ≤ m) (hgap : gap ≤ ((r / A) ^ (1 / θ) / D) ^ 2)
    (htransport : energy ≤ m / 4 → ‖v - u‖ ≤ A * (D * Real.sqrt gap) ^ θ) :
    m / 4 < energy := by
  by_contra! hbad
  have hres := (htransport hbad).trans (radius_of_standoff hA hD hr0 hθ hgap)
  have hp : 1 ≤ ‖u‖ ^ 2 + r ^ 2 := by
    calc
      1 = _ := hpyth
      _ ≤ _ := by gcongr
  linarith [energy_near_density T hm hv hu hres hp hr hB hsmall hline hlower]

end PlasmaLean.Stability.QuantifiedLinerGap
