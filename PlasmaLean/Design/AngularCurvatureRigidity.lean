/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FermionWallPressure
public import PlasmaLean.Theory.Contract.FinitePulse
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Angular diffusion, curvature and material pressure

The boundary curvature functional applied to even Legendre modes detects
each nonconstant mode. The finite-spectrum test evaluates the heat history
on an arbitrary infinite set of optical-time samples in a finite gate.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AngularCurvatureRigidity

open MeasureTheory Set Polynomial

/-- Odd Legendre quotient integrals on [0,1], starting with P₁(u)/u. -/
def oddQuotient : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(2 * (k+1 : ℝ)) / (2 * k + 3) * oddQuotient k

/-- The full curvature moment on [-1,1] of degree 2(k+1). -/
def curvatureMode (k : ℕ) : ℝ := 4 * (k+1 : ℝ) * oddQuotient k

theorem odd_quotient_ne (k : ℕ) : oddQuotient k ≠ 0 := by
  induction k with
  | zero => norm_num [oddQuotient]
  | succ k ih =>
    simp only [oddQuotient]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)) ih

theorem curvature_mode_ne (k : ℕ) : curvatureMode k ≠ 0 :=
  mul_ne_zero (by dsimp; positivity) (odd_quotient_ne k)

theorem first_two_modes : curvatureMode 0 = 4 ∧ curvatureMode 1 = -16 / 3 := by
  norm_num [curvatureMode, oddQuotient]

/-- The actual quadratic Legendre mode in the full curvature integral. -/
theorem quadratic_integral : (∫ x in (-1 : ℝ)..1, 3 * (1 - x^2)) = 4 := by
  let F (x : ℝ) := 3*x - x^3
  have h (x : ℝ) : HasDerivAt F (3 * (1 - x^2)) x := by
    unfold F
    convert (((hasDerivAt_id' x).const_mul 3).sub (hasDerivAt_pow 3 x)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => h x)
    ((show Continuous (fun x : ℝ => 3*(1-x^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num [F]

/-- The quartic moment, including both grazing hemispheres. -/
theorem quartic_integral :
    (∫ x in (-1 : ℝ)..1, (1 - x^2) * (35*x^2 - 15) / 2) = -16 / 3 := by
  let F (x : ℝ) := -(7*x^5)/2 + 25*x^3/3 - 15*x/2
  have h (x : ℝ) : HasDerivAt F ((1 - x^2) * (35*x^2 - 15) / 2) x := by
    unfold F
    convert (((((hasDerivAt_pow 5 x).const_mul 7).neg.div_const 2).add
      (((hasDerivAt_pow 3 x).const_mul 25).div_const 3)).sub
      (((hasDerivAt_id' x).const_mul 15).div_const 2)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => h x)
    ((show Continuous (fun x : ℝ => (1-x^2)*(35*x^2-15)/2) by fun_prop).intervalIntegrable _ _)]
  norm_num [F]

/-- Eigenvalue of minus half the angular Laplacian in degree 2(k+1). -/
def opticalExponent (k : ℕ) : ℕ := (k+1) * (2*k+3)

theorem optical_exponents_injective : Function.Injective opticalExponent := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro k
  dsimp [opticalExponent]
  nlinarith

/-- No finite nonisotropic modal combination can keep its curvature zero
over infinitely many distinct optical-time samples. -/
theorem finite_spectrum_rigidity (modes : Finset ℕ) (c : ℕ → ℝ) (samples : Set ℝ)
    (many : samples.Infinite)
    (zero : ∀ x ∈ samples, ∑ k ∈ modes, (c k * curvatureMode k) * x ^ opticalExponent k = 0)
    {j : ℕ} (active : j ∈ modes) : c j = 0 := by
  classical
  let P : ℝ[X] := ∑ k ∈ modes, monomial (opticalExponent k) (c k * curvatureMode k)
  have vanish : P = 0 := P.eq_zero_of_infinite_isRoot (many.mono (by
    intro x hx
    simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      using zero x hx))
  have entry := congrArg (fun p : ℝ[X] => p.coeff (opticalExponent j)) vanish
  simp only [P, finsetSum_coeff, coeff_monomial_apply, optical_exponents_injective.eq_iff,
    Finset.sum_ite_eq', ite_eq_left active, coeff_zero] at entry
  exact (mul_eq_zero.mp entry).resolve_right (curvature_mode_ne _)

/-- The quadrupole and all faster angular modes occupy disjoint decay bands
when the spread in deflection frequencies is strictly less than 10/3. -/
theorem separated_frequencies {lo hi b₂ bHigher : ℝ} {degree : ℕ}
    (positive : 0 < lo) (spread : 3 * hi < 10 * lo) (upper : b₂ ≤ hi)
    (lower : lo ≤ bHigher) (high : 4 ≤ degree) :
    3*b₂ < (degree : ℝ) * (degree+1) / 2 * bHigher := by
  have hd : (4 : ℝ) ≤ degree := by exact_mod_cast high
  have eigen : (10 : ℝ) ≤ (degree : ℝ) * (degree+1) / 2 := by nlinarith
  calc
    _ ≤ 3*hi := by linarith
    _ < 10*lo := spread
    _ ≤ 10*bHigher := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right eigen (positive.le.trans lower)

/-- At the threshold two distinct shell harmonics cancel at every optical
time even though their quadrupole is nonzero. -/
theorem resonant_pair (a q : ℝ) :
    curvatureMode 0 * (4*a*q) + curvatureMode 1 * (3*a*q) = 0 := by
  rw [first_two_modes.1, first_two_modes.2]
  ring

/-- Spin-limited electron counts imply an inertia bound without a density
measurement. The other charged species in this estimate is deuterium. -/
theorem unrestricted_inertia {n p M : ℝ} (pressure : p ≤ 955137)
    (fermi : n ≤ 3 * 1.000001 * p / (9.109e-31 * 165000 ^ 2) +
      (8 * (22 / 7) / 15) * (2 / (6.62607015e-34) ^ 3) * (9.11e-31 * 165000) ^ 3)
    (inertia : M ≤ 3.345e-27 * n + 3 * p / 299792458 ^ 2) : n < 1.55e26 ∧ M < 0.52 := by
  norm_num at fermi
  constructor <;> linarith

theorem measured_inertia {n p M : ℝ} (density : n ≤ 6e22) (pressure : p ≤ 955137)
    (inertia : M ≤ 3.345e-27 * n + 3 * p / 299792458 ^ 2) : M < 0.000202 := by linarith

/-- Trial normal speeds in the relativistic moment inequality give both a
power floor for an isotropic stress and a stress ceiling for a cool readout. -/
theorem material_prices {P M Q : ℝ}
    (support : ∀ v : ℝ, 0 ≤ v → 3*v*P-v^3*M ≤ 8*Q) :
    (M ≤ 0.52 → (480652 ≤ P → 115e6 < Q) ∧ (Q ≤ 600 → P < 145)) ∧
    (M ≤ 0.000202 → (480652 ≤ P → 5.8e9 < Q) ∧ (Q ≤ 600 → P < 11)) := by
  constructor
  · intro mass
    exact ⟨fun hp => by linarith only [support 960 (by norm_num), hp, mass],
      fun heat => by linarith only [support 17 (by norm_num), heat, mass]⟩
  · intro mass
    exact ⟨fun hp => by linarith only [support 49000 (by norm_num), hp, mass],
      fun heat => by linarith only [support 230 (by norm_num), heat, mass]⟩

/-- A measured coverage of the spectral test already excludes the mean heat
cap. No condition on the angular model on the rest of the wall is needed. -/
theorem patch_excludes_mean {fraction meanHeat : ℝ}
    (area : 0.00000522 ≤ fraction) (coverage : fraction * 115e6 ≤ meanHeat) :
    600 < meanHeat := by linarith

/-- Shellwise Duhamel bound even when frequencies vary arbitrarily across
species, radius and time. Each initial directional deficit is at most its
shell pressure because the initial normal stress is nonnegative. -/
theorem surviving_deficit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (initial deficit survival : X → ℝ) {maximum h₀ h P source : ℝ}
    (bounds : ∀ᵐ x ∂μ, 0 ≤ initial x ∧ deficit x ≤ initial x ∧
      0 ≤ survival x ∧ survival x ≤ maximum)
    (hi : Integrable initial μ)
    (hd : Integrable (fun x => survival x * deficit x) μ)
    (start : (∫ x, initial x ∂μ) = h₀)
    (finish : h - P = (∫ x, survival x * deficit x ∂μ) + source) :
    h - P - maximum * h₀ ≤ source := by
  have cmp := integral_mono_ae hd (hi.const_mul maximum) (by
    filter_upwards [bounds] with x hx
    exact (mul_le_mul_of_nonneg_left hx.2.1 hx.2.2.1).trans
      (mul_le_mul_of_nonneg_right hx.2.2.2 hx.1))
  rw [integral_const_mul, start] at cmp
  linarith

/-- Even zero angular exposure leaves a positive net directional supply
requirement under the spin-only density bound during the burn ramp. -/
theorem rising_gate_supply {h h₀ P source : ℝ} (up : 159335 ≤ h - h₀) (cap : P ≤ 145)
    (budget : h - P - h₀ ≤ source) : 159190 ≤ source := by linarith

/-- Native finite-pulse rejection from the shell deficit and area-averaged
material moments of the same history. This allows arbitrary shell clocks. -/
theorem no_pulse_of_small_supply {s : Contract.PulseSpec} (hist : Contract.PulseHistory s.duration)
    {t h h₀ P M source : ℝ} (gate : t ∈ Icc (0 : ℝ) s.duration)
    (peak : (s.wallFluxLimit : ℝ) ≤ 600) (mass : M ≤ 0.52)
    (support : ∀ v : ℝ, 0 ≤ v → 3 * v * P - v ^ 3 * M ≤ 8 * hist.wallHeatFlux t)
    (up : 159335 ≤ h - h₀) (budget : h - P - h₀ ≤ source) (small : source < 159190) :
    ¬ Contract.FinitePulsePerformance s hist := by
  intro accepted
  have heat := (accepted.maintained.2.wall t gate).2.2.trans peak
  have normal := ((material_prices support).1 mass).2 heat
  exact (not_lt_of_ge (rising_gate_supply up normal.le budget)) small

/-- A modest angular exposure forces measurable normal stress even at flat
scalar pressure. The bound uses exp(-x) ≤ 1/(1+x). -/
theorem short_quadrupole_clock {h h₀ P z : ℝ} (positive : 480652 ≤ h₀)
    (noDrop : h₀ ≤ h) (optical : z ≤ Real.exp (-0.000024))
    (unforced : h - P ≤ z * h₀) : 11 < P := by
  have den : (0 : ℝ) < 1 + 0.000024 := by norm_num
  have hExp : 1 + (0.000024 : ℝ) ≤ Real.exp 0.000024 := by
    linarith only [Real.add_one_le_exp (0.000024 : ℝ)]
  have small : z ≤ (1 + 0.000024)⁻¹ := by
    rw [Real.exp_neg] at optical
    exact optical.trans (inv_anti₀ den hExp)
  have bound := mul_le_mul_of_nonneg_right small (show 0 ≤ h₀ by linarith)
  norm_num at bound
  linarith

/-- The spatial or anisotropic source required by a common Lorentz clock
over a finite gate. All endpoints are those of the same pressure history. -/
theorem required_supply (h P clock : ℝ → ℝ) {a b cap floor rise supply : ℝ}
    (order : a ≤ b) (freq : ∀ t ∈ Icc a b, 0 ≤ clock t)
    (bounds : ∀ t ∈ Icc a b, floor ≤ h t ∧ P t ≤ cap) (start : 0 ≤ P a)
    (growth : rise ≤ h b - h a)
    (hi : IntervalIntegrable clock volume a b)
    (hj : IntervalIntegrable (fun t => 3 * (h t - P t) * clock t) volume a b)
    (balance : supply = (h b - P b) - (h a - P a) + ∫ t in a..b, 3 * (h t - P t) * clock t) :
    rise - cap + 3*(floor-cap)*(∫ t in a..b, clock t) ≤ supply := by
  have cmp := intervalIntegral.integral_mono_on (μ := volume) order
    (hi.const_mul (3*(floor-cap))) hj (fun t ht =>
      mul_le_mul_of_nonneg_right (by linarith [(bounds t ht).1, (bounds t ht).2]) (freq t ht))
  rw [intervalIntegral.integral_const_mul] at cmp
  linarith [(bounds b ⟨order, le_rfl⟩).2]

theorem gate_price {optical supply : ℝ} (elapsed : 1.5 ≤ optical)
    (balance : 159335 - 11 + 3 * (480652 - 11) * optical ≤ supply) : 2.32e6 < supply := by
  linarith

end PlasmaLean.Design.AngularCurvatureRigidity
