/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ColdMantleCurrent
import Mathlib.Tactic

/-!
# Positive cold carriers that cancel the first current derivative

The two species can compensate their ordinary momentum flux while adding in
the charge-weighted velocity flux. The manuscript constructs smooth positive
Jüttner perturbations in a flat periodic helix and derives its Maxwell jets.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ColdQuadrupoleCarriers

open MeasureTheory

/-- One positive two-species response fixes two opposite amplitudes: a
specified moment cancels, and the differently weighted moment hits its target. -/
theorem match_opposite_species {Pe PD Ve VD target : ℝ} (hp : 0 < Pe) (hd : 0 < PD)
    (hv : 0 < Ve) (hvD : 0 ≤ VD) (ht : 0 < target) :
    ∃ e > 0, ∃ d > 0, e * Pe = d * PD ∧ e * Ve + d * VD = target ∧
      e ≤ target / Ve ∧ d = e * (Pe / PD) := by
  let r := Pe / PD
  have hr : 0 < r := div_pos hp hd
  have h : 0 < Ve + r * VD := add_pos_of_pos_of_nonneg hv (mul_nonneg hr.le hvD)
  let e := target / (Ve + r * VD)
  have he : 0 < e := div_pos ht h
  refine ⟨e, he, e * r, mul_pos he hr, ?_, ?_, ?_, rfl⟩
  · dsimp [r]
    field_simp
  · have heq := div_mul_cancel₀ target h.ne'
    change e * (Ve + r * VD) = target at heq
    linarith only [heq]
  · exact div_le_div_of_nonneg_left ht.le hv (le_add_of_nonneg_right (mul_nonneg hr.le hvD))

/-- A lower bound for the first speed moment from the second and fourth
moments, for speed normalized by √(θ/m). The polynomial majorant follows
from x(x−3)²(x+6) ≥ 0 and is integrated against the actual momentum law. -/
theorem smoothed_mean_speed {X : Type*} [MeasurableSpace X] (μ : Measure X) (x : X → ℝ)
    (hn : ∀ᵐ p ∂μ, 0 ≤ x p) (h₁ : Integrable x μ)
    (h₂ : Integrable (fun p => x p ^ 2) μ) (h₄ : Integrable (fun p => x p ^ 4) μ)
    (second : 2.98 ≤ ∫ p, x p ^ 2 ∂μ) (fourth : (∫ p, x p ^ 4 ∂μ) ≤ 24) :
    1 < ∫ p, x p ∂μ := by
  have hp : ∀ᵐ p ∂μ, 27 * x p ^ 2 ≤ x p ^ 4 + 54 * x p := by
    filter_upwards [hn] with p h
    nlinarith only [mul_nonneg (mul_nonneg h (sq_nonneg (x p - 3)))
      (show 0 ≤ x p + 6 by linarith)]
  have hi := integral_mono_ae (h₂.const_mul 27) (h₄.add (h₁.const_mul 54)) hp
  change (∫ p, 27 * x p ^ 2 ∂μ) ≤ ∫ p, x p ^ 4 + 54 * x p ∂μ at hi
  rw [integral_add h₄ (h₁.const_mul 54), integral_const_mul, integral_const_mul] at hi
  linarith

/-- Certified nominal electron response per unit dimensionless amplitude.
The thermal and moment hypotheses are SI lower bounds from the reference gas. -/
theorem electron_capacity {en thetaOverMass v2 speed evenCap oddCap : ℝ}
    (charge : 1.602e-6 ≤ en) (thermal : 1.75e13 ≤ thetaOverMass)
    (second : 2.98 * thetaOverMass ≤ v2) (first : 4.18e6 ≤ speed)
    (quad : evenCap = 2 * en * v2 / 15) (dip : oddCap = en * speed / 3) :
    1.11e7 < evenCap ∧ 2.23 < oddCap := by
  have hv : 2.98 * 1.75e13 ≤ v2 := by linarith
  have h₁ := mul_le_mul charge hv (by norm_num) (by linarith : 0 ≤ en)
  have h₂ := mul_le_mul charge first (by norm_num) (by linarith : 0 ≤ en)
  constructor <;> linarith

/-- At five teslas and unit relaxation rate, sufficient capacity remains for
strictly positive spectra on each species at every 0 < k ≤ 2×10⁻⁷ /m. -/
theorem nominal_amplitudes {μ k h w : ℝ} (hm : 1.2566e-6 ≤ μ) (hk : k ≤ 2e-7)
    (he : μ * h * 1.11e7 ≤ 5) (ho : μ * w * 2.23 ≤ 5 * k) :
    h < 0.36 ∧ w < 0.36 := by
  constructor
  · by_contra! bad
    nlinarith only [he, mul_le_mul hm bad (by norm_num) (by linarith : 0 ≤ μ)]
  · by_contra! bad
    nlinarith only [hk, ho, mul_le_mul hm bad (by norm_num) (by linarith : 0 ≤ μ)]

/-- Pointwise strict positivity remains after superposing a bounded dipole
and quadrupole, including directions in which both lower the phase density. -/
theorem spectrum_positive {h w Q D : ℝ} (hQ : |Q| ≤ 1) (hD : |D| ≤ 1)
    (margin : |h| + |w| < 1) : 0 < 1 + h * Q + w * D := by
  have hq : |h * Q| ≤ |h| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hQ (abs_nonneg h)
  have hd : |w * D| ≤ |w| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hD (abs_nonneg w)
  linarith only [neg_le_abs (h * Q), neg_le_abs (w * D), margin, hq, hd]

/-- Increasing both matched quadrupoles preserves total pressure, while the
initial parallel current derivative changes sign at the cancellation value. -/
theorem overshoot_current_derivative {k d amplitude : ℝ}
    (hk : 0 < k) (hd : 0 < d) (hA : 0 < amplitude) :
    k * (-(1 + d) * amplitude) + k * amplitude < 0 := by
  nlinarith only [mul_pos (mul_pos hk hd) hA]

/-- Helical angular moments yield a nonzero second parallel current derivative
and a strictly negative fourth magnetic derivative after the first cancellation.
Here aFlux is A_{az}, τ is the bzz third moment, mag₄ is the spatially averaged
fourth derivative of the b-component of the magnetic field. -/
theorem fourth_jet {k ν B μ ε aFlux τ j₁ aRate j₂ mag₄ : ℝ}
    (hk : 0 < k) (hν : 0 < ν) (hB : 0 < B) (hμ : 0 < μ) (hε : 0 < ε)
    (hτ : τ ≤ 0) (tune : aFlux = -(ν * B / μ))
    (first : j₁ = k * aFlux + ν * k * B / μ)
    (fluxRate : aRate = -k * τ - ν * aFlux) (second : j₂ = k * aRate - ν * j₁)
    (maxwell : ε * mag₄ = -k * j₂) :
    j₁ = 0 ∧ k * ν ^ 2 * B / μ ≤ j₂ ∧
      mag₄ ≤ -(k ^ 2 * ν ^ 2 * B / (μ * ε)) ∧ mag₄ < 0 := by
  have zero : j₁ = 0 := by rw [first, tune]; ring
  have lower : k * ν ^ 2 * B / μ ≤ j₂ := by
    calc
      _ ≤ k * ν ^ 2 * B / μ - k ^ 2 * τ := by
        linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hτ]
      _ = j₂ := by rw [second, zero, fluxRate, tune]; ring
  have neg : mag₄ ≤ -(k ^ 2 * ν ^ 2 * B / (μ * ε)) := by
    have hl := mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ).mp lower) hk.le
    rw [le_neg, div_le_iff₀ (mul_pos hμ hε)]
    nlinarith only [hl, congrArg (fun a => μ * a) maxwell]
  exact ⟨zero, lower, neg, neg.trans_lt (neg_neg_of_pos (by positivity))⟩

end PlasmaLean.Design.ColdQuadrupoleCarriers
