/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.CylinderInterfaceGap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stepped pressure and a passive wall: the elementary parts (Q-30(b), N-44, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-30(b) paper, pp. 1–12, assessed in N-220.

Theorem 1 of the source (KAM tori, analytic collar, period-independent transfer, §8–9) is not
formalized here. This module proves the explicit steps.

* `jump_identity`: `b² + c² − 1 = 2p` for `c² = s`, `b² = 1 − 3s/4`, `p = s/8`.
* `frequency_at_c`, `frequency_hasDerivAt`, `frequency_deriv_pos`: `ω(P) = P/√(1 + s/4 − P²)`
  has `ω(c) = c/b` and `ω′(c) > 0`; `exterior_frequency_strictAnti`, `limiting_action`.
* **Dirichlet test functions** (§6, without special functions): `core_energy`
  (`r^M` gives `M + κ²/(2(M + 1))`) and `shell_energy` (`1` gives `M² log h + κ²(h² − 1)/2`).
  `floor_of_dirichlet` derives the hypotheses `hp`, `hn`, `hw` of
  `CylinderInterfaceGap.nonaxisymmetric_floor` from the Dirichlet principle and a wall at
  `1 < h ≤ 1 + s/16` (`wall_D_le`, `wall_budget`).
* `sheet_current_bounds`, `cap_needs`, `beta_small`: about 10 MA at `a = 1` m, `Bᵢ = 5` T,
  `s = 4/25`; a 100 kA cap needs `√s < 0.004`, so `s/4 < 4 × 10⁻⁶`.
* `transfer_identity`: `(1 − s/32)(s + s²/8) − s = s²(3/32 − s/256)`.
-/

@[expose] public section
noncomputable section

open Real Set intervalIntegral

namespace PlasmaLean.Stability.SteppedPressure

/-! ### Interface data -/

theorem jump_identity {s b c : ℝ} (hb : b ^ 2 = 1 - 3 * s / 4) (hc : c ^ 2 = s) :
    b ^ 2 + c ^ 2 - 1 = 2 * (s / 8) := by
  rw [hb, hc]; ring

/-- The limiting cell frequency `ω(P) = P/√(1 + s/4 − P²)`. -/
def ω (s P : ℝ) : ℝ := P / √(1 + s / 4 - P ^ 2)

theorem frequency_at_c {s b c : ℝ} (hb0 : 0 < b) (hb : b ^ 2 = 1 - 3 * s / 4)
    (hc : c ^ 2 = s) : ω s c = c / b := by
  rw [ω, show 1 + s / 4 - c ^ 2 = b ^ 2 by rw [hb, hc]; ring, Real.sqrt_sq hb0.le]

theorem frequency_hasDerivAt {s P : ℝ} (h : P ^ 2 < 1 + s / 4) :
    HasDerivAt (ω s) ((1 + s / 4) / ((1 + s / 4 - P ^ 2) * √(1 + s / 4 - P ^ 2))) P := by
  have hp : 0 < 1 + s / 4 - P ^ 2 := by linarith
  have hq : 0 < √(1 + s / 4 - P ^ 2) := Real.sqrt_pos.mpr hp
  have hs : HasDerivAt (fun P => √(1 + s / 4 - P ^ 2))
      (-(2 * P) / (2 * √(1 + s / 4 - P ^ 2))) P := by
    have := ((hasDerivAt_pow 2 P).const_sub (1 + s / 4)).sqrt hp.ne'
    simpa using this
  have := (hasDerivAt_id P).div hs hq.ne'
  refine this.congr_deriv ?_
  have hsq : √(1 + s / 4 - P ^ 2) ^ 2 = 1 + s / 4 - P ^ 2 := Real.sq_sqrt hp.le
  simp only [id]
  set q := √(1 + s / 4 - P ^ 2) with hqdef
  set X := 1 + s / 4 - P ^ 2 with hX
  have hX0 : X ≠ 0 := hp.ne'
  rw [hsq]
  field_simp
  rw [hsq]
  ring

theorem frequency_deriv_pos {s P : ℝ} (hs : 0 < s) (h : P ^ 2 < 1 + s / 4) :
    0 < (1 + s / 4) / ((1 + s / 4 - P ^ 2) * √(1 + s / 4 - P ^ 2)) := by
  have hp : 0 < 1 + s / 4 - P ^ 2 := by linarith
  have := Real.sqrt_pos.mpr hp
  positivity

/-- The exterior frequency `c/(b r²)` is strictly decreasing for `r > 0`. -/
theorem exterior_frequency_strictAnti {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn (fun r : ℝ => c / (b * r ^ 2)) (Ioi 0) := by
  intro r hr r' hr' hlt
  have h1 : r ^ 2 < r' ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hr) (by norm_num)
  have : 0 < r ^ 2 := pow_pos hr 2
  exact div_lt_div_of_pos_left hc (by positivity) (by nlinarith)

/-- The limiting action `∫_1^r b ρ dρ = b(r² − 1)/2`. -/
theorem limiting_action (b r : ℝ) : ∫ ρ in (1 : ℝ)..r, b * ρ = b * (r ^ 2 - 1) / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-! ### Dirichlet test functions -/

/-- **Core test function `r^M`**: `∫₀¹ ((M r^{M−1})² + (M²/r² + κ²)(r^M)²) r dr
= M + κ²/(2(M + 1))`. -/
theorem core_energy {M κ : ℝ} (hM : 1 ≤ M) :
    ∫ r in (0 : ℝ)..1, ((M * r ^ (M - 1)) ^ 2 + (M ^ 2 / r ^ 2 + κ ^ 2) * (r ^ M) ^ 2) * r =
      M + κ ^ 2 / (2 * (M + 1)) := by
  have hpt : ∀ r ∈ uIcc (0 : ℝ) 1,
      ((M * r ^ (M - 1)) ^ 2 + (M ^ 2 / r ^ 2 + κ ^ 2) * (r ^ M) ^ 2) * r =
        2 * M ^ 2 * r ^ (2 * M - 1) + κ ^ 2 * r ^ (2 * M + 1) := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    rcases hr.1.eq_or_lt with h0 | hpos
    · subst h0
      rw [mul_zero, Real.zero_rpow (by linarith : 2 * M - 1 ≠ 0),
        Real.zero_rpow (by linarith : 2 * M + 1 ≠ 0)]
      ring
    · have e1 : (r ^ (M - 1)) ^ 2 * r = r ^ (2 * M - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
        congr 1; push_cast; ring
      have e2 : (r ^ M) ^ 2 * r = r ^ (2 * M + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
        congr 1; push_cast; ring
      have e3 : (r ^ M) ^ 2 / r ^ 2 * r = r ^ (2 * M - 1) := by
        rw [← e1]
        rw [Real.rpow_sub_one hpos.ne']
        field_simp
      calc ((M * r ^ (M - 1)) ^ 2 + (M ^ 2 / r ^ 2 + κ ^ 2) * (r ^ M) ^ 2) * r
          = M ^ 2 * ((r ^ (M - 1)) ^ 2 * r) + M ^ 2 * ((r ^ M) ^ 2 / r ^ 2 * r) +
              κ ^ 2 * ((r ^ M) ^ 2 * r) := by ring
        _ = _ := by rw [e1, e2, e3]; ring
  rw [integral_congr hpt, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith))]
  · simp only [Real.one_rpow, Real.zero_rpow (by linarith : 2 * M - 1 + 1 ≠ 0),
      Real.zero_rpow (by linarith : 2 * M + 1 + 1 ≠ 0), sub_zero]
    have hM0 : M ≠ 0 := by linarith
    have hM1 : M + 1 ≠ 0 := by linarith
    field_simp
    ring
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _

/-- **Shell test function `1`**: `∫₁ʰ (M²/r² + κ²) r dr = M² log h + κ²(h² − 1)/2`. -/
theorem shell_energy {M κ h : ℝ} (hh : 1 ≤ h) :
    ∫ r in (1 : ℝ)..h, (M ^ 2 / r ^ 2 + κ ^ 2) * r = M ^ 2 * log h + κ ^ 2 * (h ^ 2 - 1) / 2 := by
  have hpt : ∀ r ∈ uIcc (1 : ℝ) h, (M ^ 2 / r ^ 2 + κ ^ 2) * r = M ^ 2 * (1 / r) + κ ^ 2 * r := by
    intro r hr
    rw [uIcc_of_le hh] at hr
    have : r ≠ 0 := by linarith [hr.1]
    field_simp
  have hsub : uIcc (1 : ℝ) h ⊆ Ioi 0 := by
    rw [uIcc_of_le hh]; intro r hr; exact lt_of_lt_of_le one_pos hr.1
  rw [integral_congr hpt, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_div_of_pos one_pos (by linarith),
    integral_id]
  · rw [div_one]; ring
  · exact (intervalIntegrable_one_div (fun r hr => (hsub hr).ne') (by fun_prop)).const_mul _
  · exact (continuous_id.intervalIntegrable _ _).const_mul _

/-- The wall coefficient `D = (h² − 1)/2 ≤ 129 s/2048` for `1 ≤ h ≤ 1 + s/16`, `s ≤ 1/4`. -/
theorem wall_D_le {s h : ℝ} (hs : 0 < s) (hsmax : s ≤ 1 / 4) (h1 : 1 ≤ h) (h2 : h ≤ 1 + s / 16) :
    (h ^ 2 - 1) / 2 ≤ 129 * s / 2048 := by
  nlinarith

/-- **The wall budget** `log h + s D/β² ≤ s/8` with `β² = 1 − 3s/4`, `D = (h² − 1)/2`. -/
theorem wall_budget {s h : ℝ} (hs : 0 < s) (hsmax : s ≤ 1 / 4) (h1 : 1 < h)
    (h2 : h ≤ 1 + s / 16) :
    log h + s * ((h ^ 2 - 1) / 2) / (1 - 3 * s / 4) ≤ s / 8 := by
  have hlog : log h ≤ h - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hD := wall_D_le hs hsmax h1.le h2
  have hβ : 0 < 1 - 3 * s / 4 := by linarith
  have hfrac : s * ((h ^ 2 - 1) / 2) / (1 - 3 * s / 4) ≤ s * (129 * s / 2048) / (13 / 16) := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD hs.le) (by norm_num)
      (by linarith)
  have e : s * (129 * s / 2048) / (13 / 16) = s * s * (129 / 1664) := by ring
  rw [e] at hfrac
  nlinarith

/-- **The Dirichlet principle discharges `hp`, `hn`, `hw`.** If the plasma coefficient is
`P = κ²/E_c` and the vacuum coefficient `N = 1/E_v`, where the minimal energies are positive and
at most those of the test functions `r^m` and `1`, then with a wall at `1 < h ≤ 1 + s/16`
the floor `s²/8 ≤ P + (mc − κβ)² N − s` of `nonaxisymmetric_floor` holds. -/
theorem floor_of_dirichlet {s c β m κ h Ec Ev P N : ℝ}
    (hs : 0 < s) (hsmax : s ≤ 1 / 4) (hc : 0 < c) (hc2 : c ^ 2 = s)
    (hβ : 0 < β) (hβ2 : β ^ 2 = 1 - 3 * s / 4) (hm : 1 ≤ m) (hk : 0 ≤ κ)
    (h1 : 1 < h) (h2 : h ≤ 1 + s / 16)
    (hEc : 0 < Ec)
    (hEc_le : Ec ≤ ∫ r in (0 : ℝ)..1,
      ((m * r ^ (m - 1)) ^ 2 + (m ^ 2 / r ^ 2 + κ ^ 2) * (r ^ m) ^ 2) * r)
    (hEv : 0 < Ev) (hEv_le : Ev ≤ ∫ r in (1 : ℝ)..h, (m ^ 2 / r ^ 2 + κ ^ 2) * r)
    (hP : P = κ ^ 2 / Ec) (hN : N = 1 / Ev) :
    s ^ 2 / 8 ≤ P + (m * c - κ * β) ^ 2 * N - s := by
  rw [core_energy hm] at hEc_le
  rw [shell_energy h1.le] at hEv_le
  have hlog : 0 < log h := Real.log_pos h1
  refine CylinderInterfaceGap.nonaxisymmetric_floor (ℓ := log h) (D := (h ^ 2 - 1) / 2)
    hs hsmax hc hc2 hβ hβ2 hm hk hlog (by nlinarith) ?_ ?_ ?_
  · rw [hβ2]; exact wall_budget hs hsmax h1 h2
  · rw [hP]; exact div_le_div_of_nonneg_left (sq_nonneg κ) hEc hEc_le
  · rw [hN]
    have : m ^ 2 * log h + κ ^ 2 * ((h ^ 2 - 1) / 2) = m ^ 2 * log h + κ ^ 2 * (h ^ 2 - 1) / 2 := by
      ring
    rw [this]
    exact one_div_le_one_div_of_le hEv hEv_le

/-! ### Currents -/

/-- `μ₀` as fixed by the source. -/
def mu0 : ℝ := 1.25663706e-6

/-- At `a = 1` m, `Bᵢ = 5` T, `s = 4/25`: `2π a Bᵢ √s/μ₀` is about 10 MA. -/
theorem sheet_current_bounds :
    9.9e6 < 2 * π * 1 * 5 * √(4 / 25) / mu0 ∧ 2 * π * 1 * 5 * √(4 / 25) / mu0 < 10.1e6 := by
  have hs : √(4 / 25 : ℝ) = 2 / 5 := by
    rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  rw [hs, mu0]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- A cap of 100 kA on `2π a Bᵢ √s/μ₀` at these `a, Bᵢ` forces `√s < 0.004`. -/
theorem cap_needs {σ : ℝ} (h : 2 * π * 1 * 5 * σ / mu0 ≤ 1e5) : σ < 0.004 := by
  have hπ := pi_gt_d20
  rw [div_le_iff₀ (by simp only [mu0]; norm_num), mu0] at h
  nlinarith

/-- Then the reference plasma beta `s/4` is below `4 × 10⁻⁶`. -/
theorem beta_small {s : ℝ} (h : √s < 0.004) : s / 4 < 4e-6 := by
  have : s < 0.004 ^ 2 := by
    rwa [Real.sqrt_lt' (by norm_num)] at h
  linarith

/-- The algebraic identity of the period-independent transfer. -/
theorem transfer_identity (s : ℝ) :
    (1 - s / 32) * (s + s ^ 2 / 8) - s = s ^ 2 * (3 / 32 - s / 256) := by ring

end PlasmaLean.Stability.SteppedPressure
