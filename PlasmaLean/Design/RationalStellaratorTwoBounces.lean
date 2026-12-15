/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.RationalStellarator
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# "Two bounces on the rational stellarator": the elementary parts (N-213, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), N-213, pp. 13–17, assessed in N-220.

The orbit theorem itself (every covered birth makes four parallel-velocity reversals with
radial diameter below 21.6 mm, from 24 960 interval boxes) rests on an unsupplied interval
certificate and is not formalized. Here:

* `helical_potential_eq`: the source's potential
  `Φ = φ + ((F² − 4z²) cos 2φ − z(F(F − 4) − 4z²) sin 2φ)/(16R²)`, `F = R² − 1`, is the potential
  of `RationalStellarator.field (1/4)`: its helical part is `(1/16) H` in cylindrical
  coordinates, and `field_quarter` writes the field as `∇φ + (1/16) ∇H`.
* `muStar_bounds`, `u_bounds`, `pitch_bounds`, `delta_lt`: the birth-box arithmetic.
* `horizon_dimensionless`, `horizon_electron`, `horizon_deuteron`, `horizon_triton`: the horizon
  `53 R₀ √(m/Θ)` is `53 √μ*` in dimensionless time; about 30.3 μs, 1.84 ms and 2.25 ms.
* `covered_mass_gt`, `covered_fraction_gt`: the Maxwellian mass of the covered births exceeds
  `4.6 × 10⁻¹⁰`, and `8 × 10⁻⁹` of the trapped reference bound.
* `excursion_eq`, `rotation_gt`: `0.0009 R₀ = 21.6` mm at `R₀ = 24` m; `12.73 > 4π`.
-/

@[expose] public section
noncomputable section

open Real

namespace PlasmaLean.Design.RationalStellaratorTwoBounces

open PlasmaLean.Fields RationalStellarator

/-! ### The field -/

/-- A point in cylindrical coordinates. -/
def cyl (R φ z : ℝ) : Space := WithLp.toLp 2 ![R * cos φ, R * sin φ, z]

/-- **The source's potential is that of `field (1/4)`.** In cylindrical coordinates the
helical part `(1/4)/4 · H` of the rational stellarator potential is
`((F² − 4z²) cos 2φ − z(F(F − 4) − 4z²) sin 2φ)/(16R²)` with `F = R² − 1`. -/
theorem helical_potential_eq {R : ℝ} (hR : R ≠ 0) (φ z : ℝ) :
    (1 / 4 : ℝ) / 4 * H (cyl R φ z) =
      (((R ^ 2 - 1) ^ 2 - 4 * z ^ 2) * cos (2 * φ) -
        z * ((R ^ 2 - 1) * ((R ^ 2 - 1) - 4) - 4 * z ^ 2) * sin (2 * φ)) / (16 * R ^ 2) := by
  have hr : r2 (cyl R φ z) = R ^ 2 := by
    simp only [r2, cyl]
    change (R * cos φ) ^ 2 + (R * sin φ) ^ 2 = R ^ 2
    have := sin_sq_add_cos_sq φ
    nlinarith
  have hx : Xd (cyl R φ z) = R ^ 2 * cos (2 * φ) := by
    simp only [Xd, cyl]
    change (R * cos φ) ^ 2 - (R * sin φ) ^ 2 = _
    rw [cos_two_mul, ← sin_sq_add_cos_sq φ]; ring
  have hy : Yp (cyl R φ z) = z * R ^ 2 * sin (2 * φ) := by
    simp only [Yp, cyl]
    change 2 * (R * cos φ) * (R * sin φ) * z = _
    rw [sin_two_mul]; ring
  have hz : (cyl R φ z) 2 = z := rfl
  simp only [H, Hnum, Aq, Bq, winv, hr, hx, hy, hz]
  field_simp
  ring

/-- `field (1/4) = ∇φ + (1/16) ∇H`. -/
theorem field_quarter (y : Space) : field (1 / 4) y = toroidal y + (1 / 16 : ℝ) • gradH y := by
  rw [field]; norm_num

/-! ### The birth box -/

/-- `.828 < μ* = (E/Θ)(1 − ξ²)/S < .96` from `0.9 ≤ E/Θ ≤ 1.02`, `ξ² ≤ .0053²` and
`1.07 < S < 1.086`. -/
theorem muStar_bounds {y ξ S : ℝ} (hy0 : 0.9 ≤ y) (hy1 : y ≤ 1.02) (hξ : ξ ^ 2 ≤ 0.0053 ^ 2)
    (hS0 : 1.07 < S) (hS1 : S < 1.086) :
    0.828 < y * (1 - ξ ^ 2) / S ∧ y * (1 - ξ ^ 2) / S < 0.96 := by
  have hS : 0 < S := by linarith
  have hξ0 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  constructor
  · rw [lt_div_iff₀ hS]; nlinarith
  · rw [div_lt_iff₀ hS]; nlinarith

/-- `.0048 < |u| = |ξ| √(2S/(1 − ξ²)) < .0079` for `.0033 ≤ |ξ| ≤ .0053`, `1.07 < S < 1.086`. -/
theorem u_bounds {ξ S : ℝ} (hξ0 : 0.0033 ≤ |ξ|) (hξ1 : |ξ| ≤ 0.0053) (hS0 : 1.07 < S)
    (hS1 : S < 1.086) :
    0.0048 < |ξ| * √(2 * S / (1 - ξ ^ 2)) ∧ |ξ| * √(2 * S / (1 - ξ ^ 2)) < 0.0079 := by
  have hsq : ξ ^ 2 ≤ 0.0053 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ1 2
  have hd : 0 < 1 - ξ ^ 2 := by nlinarith
  constructor
  · have h1 : (1.46 : ℝ) < √(2 * S / (1 - ξ ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hd]; nlinarith [sq_nonneg ξ]
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < |ξ|)]
  · have h1 : √(2 * S / (1 - ξ ^ 2)) < 1.4905 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hd]; nlinarith
    nlinarith [abs_nonneg ξ, Real.sqrt_nonneg (2 * S / (1 - ξ ^ 2))]

/-- The pitch `μ/E = (1 − ξ²)/(B₀ S)` at `B₀ = 12` T lies in `[.06, .11]` per tesla. -/
theorem pitch_bounds {ξ S : ℝ} (hξ : ξ ^ 2 ≤ 0.0053 ^ 2) (hS0 : 1.07 < S) (hS1 : S < 1.086) :
    0.06 ≤ (1 - ξ ^ 2) / (12 * S) ∧ (1 - ξ ^ 2) / (12 * S) ≤ 0.11 := by
  have hS : 0 < 12 * S := by linarith
  have hξ0 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  constructor
  · rw [le_div_iff₀ hS]; nlinarith
  · rw [div_le_iff₀ hS]; nlinarith

/-- `|δ| = √(m Θ μ*)/(|q| B₀ R₀) < .000061` for `m ≤ 5.01 × 10⁻²⁷` kg, `Θ = 10` keV, `μ* < .96`,
`|q| = e`, `B₀ = 12` T, `R₀ = 24` m. -/
theorem delta_lt {m μs : ℝ} (hm : m ≤ 5.01e-27) (hμ0 : 0 ≤ μs) (hμ : μs < 0.96) :
    √(m * 1.602176634e-15 * μs) / (1.602176634e-19 * 12 * 24) < 0.000061 := by
  rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
  have : m * 1.602176634e-15 * μs ≤ 5.01e-27 * 1.602176634e-15 * 0.96 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num)) hμ.le hμ0 (by positivity)
  nlinarith

/-! ### The horizon -/

/-- In `τ = t √(μ B₀/m)/R₀` the horizon `t = 53 R₀ √(m/Θ)` is `τ = 53 √μ*`, `μ* = μ B₀/Θ`. -/
theorem horizon_dimensionless {m μ B₀ Θ R₀ : ℝ} (hm : 0 < m)
    (hΘ : 0 < Θ) (hR : 0 < R₀) :
    53 * R₀ * √(m / Θ) * √(μ * B₀ / m) / R₀ = 53 * √(μ * B₀ / Θ) := by
  have e : √(m / Θ) * √(μ * B₀ / m) = √(μ * B₀ / Θ) := by
    rw [← Real.sqrt_mul (by positivity), show m / Θ * (μ * B₀ / m) = μ * B₀ / Θ by field_simp]
  calc 53 * R₀ * √(m / Θ) * √(μ * B₀ / m) / R₀ = 53 * (√(m / Θ) * √(μ * B₀ / m)) := by
        field_simp
    _ = 53 * √(μ * B₀ / Θ) := by rw [e]

private theorem horizon_bounds {m lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi)
    (h1 : (lo / 1272) ^ 2 * 1.602176634e-15 < m) (h2 : m < (hi / 1272) ^ 2 * 1.602176634e-15) :
    lo < 53 * 24 * √(m / 1.602176634e-15) ∧ 53 * 24 * √(m / 1.602176634e-15) < hi := by
  have hΘ : (0 : ℝ) < 1.602176634e-15 := by norm_num
  constructor
  · have : lo / 1272 < √(m / 1.602176634e-15) := by
      rw [Real.lt_sqrt (by positivity), lt_div_iff₀ hΘ]; exact h1
    linarith
  · have : √(m / 1.602176634e-15) < hi / 1272 := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ hΘ]; exact h2
    linarith

/-- Electrons (`m = 9.1093837015 × 10⁻³¹` kg): about 30.3 μs. -/
theorem horizon_electron :
    30.3e-6 < 53 * 24 * √(9.1093837015e-31 / 1.602176634e-15) ∧
      53 * 24 * √(9.1093837015e-31 / 1.602176634e-15) < 30.4e-6 :=
  horizon_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Deuterons (`m = 3.3435837724 × 10⁻²⁷` kg): about 1.84 ms. -/
theorem horizon_deuteron :
    1.83e-3 < 53 * 24 * √(3.3435837724e-27 / 1.602176634e-15) ∧
      53 * 24 * √(3.3435837724e-27 / 1.602176634e-15) < 1.84e-3 :=
  horizon_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Tritons (`m = 5.0073567446 × 10⁻²⁷` kg): about 2.25 ms. -/
theorem horizon_triton :
    2.24e-3 < 53 * 24 * √(5.0073567446e-27 / 1.602176634e-15) ∧
      53 * 24 * √(5.0073567446e-27 / 1.602176634e-15) < 2.25e-3 :=
  horizon_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The measure of the covered births -/

/-- The geometric factor `.010 · .04 · .0015 · .9265/(2π²(.075)²)`. -/
def geo : ℝ := 0.010 * 0.04 * 0.0015 * 0.9265 / (2 * π ^ 2 * 0.075 ^ 2)

/-- The Maxwellian mass lower bound of the covered births. -/
def coveredMass : ℝ := geo * 0.002 * (0.24 / √π) * √0.9 * exp (-1.02)

/-- The upper bound for the trapped reference mass, `.24 √1.02 e^{−.9}/√π`. -/
def referenceBound : ℝ := 0.24 * √1.02 * exp (-0.9) / √π

theorem geo_gt : 5.0065e-6 < geo := by
  have hπ := pi_lt_d4
  have hπ0 := pi_pos
  rw [geo, lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hπ0 hπ0]

theorem exp_neg_102_gt : 0.3605 < exp (-1.02) := by
  have h1 := Real.exp_one_lt_d9
  have h2 : 0.98 ≤ exp (-0.02) := by
    have := Real.add_one_le_exp (-0.02); linarith
  have e : exp (-1.02) * exp 1 = exp (-0.02) := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < exp (-1.02) := exp_pos _
  nlinarith

/-- **The covered births have Maxwellian mass above `4.6 × 10⁻¹⁰`.** -/
theorem covered_mass_gt : 4.6e-10 < coveredMass := by
  have hg := geo_gt
  have he := exp_neg_102_gt
  have hsπ : √π < 1.7725 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [pi_lt_d4]
  have hsπ0 : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have h9 : (0.9486 : ℝ) < √0.9 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq : 0.24 / 1.7725 < 0.24 / √π := by gcongr
  rw [coveredMass]
  calc (4.6e-10 : ℝ) < 5.0065e-6 * 0.002 * (0.24 / 1.7725) * 0.9486 * 0.3605 := by norm_num
    _ ≤ geo * 0.002 * (0.24 / √π) * √0.9 * exp (-1.02) := by gcongr

/-- **And more than `8 × 10⁻⁹` of the trapped reference bound.** -/
theorem covered_fraction_gt : 8e-9 * referenceBound < coveredMass := by
  have hg := geo_gt
  have hsπ0 : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have h9 : (0.9486 : ℝ) < √0.9 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h102 : √1.02 < 1.01 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have he : 0.88 ≤ exp (-0.12) := by have := Real.add_one_le_exp (-0.12); linarith
  have hsplit : exp (-1.02) = exp (-0.9) * exp (-0.12) := by rw [← Real.exp_add]; norm_num
  have h09 : 0 < exp (-0.9) := exp_pos _
  have key : 8e-9 * √1.02 < geo * 0.002 * √0.9 * exp (-0.12) := by
    calc 8e-9 * √1.02 < 8e-9 * 1.01 := by gcongr
      _ < 5.0065e-6 * 0.002 * 0.9486 * 0.88 := by norm_num
      _ ≤ geo * 0.002 * √0.9 * exp (-0.12) := by gcongr
  rw [coveredMass, referenceBound, hsplit]
  have e1 : 8e-9 * (0.24 * √1.02 * exp (-0.9) / √π) =
      (8e-9 * √1.02) * (0.24 * exp (-0.9) / √π) := by ring
  have e2 : geo * 0.002 * (0.24 / √π) * √0.9 * (exp (-0.9) * exp (-0.12)) =
      (geo * 0.002 * √0.9 * exp (-0.12)) * (0.24 * exp (-0.9) / √π) := by ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right key (by positivity)

/-! ### Small facts -/

theorem excursion_eq : (0.0009 : ℝ) * 24 = 0.0216 := by norm_num

theorem rotation_gt : 4 * π < 12.73 := by linarith [pi_lt_d2]

/-! ### The dimensionless orbit equations (p. 14) -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **`S + u²/2` is conserved** by the dimensionless equations `Ẋ = u b + δ W`, `u̇ = −b · ∇S`,
whenever the drift `W` is perpendicular to `∇S` (as `W ∝ b × ∇S` is). The parallel denominator
equal to `S` is `VacuumLittlejohnLocal.parallel_eq_norm` and `LabelDrift.velocity_vacuum`. -/
theorem dimensionless_energy {S : E → ℝ} {gS b W : E} {X : ℝ → E} {u : ℝ → ℝ} {τ δ : ℝ}
    (hS : HasGradientAt S gS (X τ)) (hX : HasDerivAt X (u τ • b + δ • W) τ)
    (hu : HasDerivAt u (-inner ℝ b gS) τ) (hW : inner ℝ W gS = 0) :
    HasDerivAt (fun s => S (X s) + u s ^ 2 / 2) 0 τ := by
  have h1 := hS.hasFDerivAt.comp_hasDerivAt τ hX
  have h2 := (hu.pow 2).div_const 2
  refine (h1.add h2).congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right,
    real_inner_comm b gS, real_inner_comm W gS, hW]
  ring

/-- `Ġ = a u + δ E₁` with `a = b · ∇G`, `E₁ = W · ∇G` (chain rule along the orbit). -/
theorem dimensionless_G {G : E → ℝ} {gG b W : E} {X : ℝ → E} {u : ℝ → ℝ} {τ δ : ℝ}
    (hG : HasGradientAt G gG (X τ)) (hX : HasDerivAt X (u τ • b + δ • W) τ) :
    HasDerivAt (fun s => G (X s)) (inner ℝ b gG * u τ + δ * inner ℝ W gG) τ := by
  refine (hG.hasFDerivAt.comp_hasDerivAt τ hX).congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right,
    real_inner_comm b gG, real_inner_comm W gG]
  ring

end Orbit

end PlasmaLean.Design.RationalStellaratorTwoBounces
