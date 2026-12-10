/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import PlasmaLean.Design.HotCoreThermalRetention
import Mathlib.Tactic

/-!
# Elastic pitch scattering in a finite hot-core pulse

The radial integral accepts conditional crossing probabilities that depend
on the launch point. The stochastic corrector and the kinetic and geometric
inputs for the benchmark are derived in N-321 and N-320.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HotCoreScattering

open MeasureTheory Set Real

/-- Real and imaginary parts of the drift cancellation on the meridional
plane, multiplying by the common positive mass-frequency denominator. -/
theorem corrector_cancellation (nu omega x y : ℝ) :
    (nu ^ 2 + omega ^ 2) * x + nu * (-omega * y - nu * x) -
        omega * (omega * x - nu * y) = 0 ∧
    (nu ^ 2 + omega ^ 2) * y + omega * (-omega * y - nu * x) +
        nu * (omega * x - nu * y) = 0 := by
  constructor <;> ring

/-- Combining bending and the corrector derivative costs just one full
squared momentum, since the radial momentum is part of the meridional one. -/
theorem curvature_budget {rad mer tor p : ℝ} (h : |rad| ≤ mer)
    (norm : tor ^ 2 + mer ^ 2 = p ^ 2) : tor ^ 2 + |rad| * mer ≤ p ^ 2 := by
  nlinarith only [norm, mul_le_mul_of_nonneg_right h ((abs_nonneg rad).trans h)]

/-- The conditional squared length of an isotropic reset projected to two
coordinates. Its two new variances sum to 2p²/3 and its cross mean vanishes. -/
theorem jump_bracket_ratio {p before : ℝ} (h : before ≤ p ^ 2) :
    2 * p ^ 2 / 3 + before ≤ (5 / 3 : ℝ) * p ^ 2 := by linarith

/-- Angularly isotropic resets give a chord length density l/2 on [0,2]. -/
theorem mean_chord : (∫ x : ℝ in 0..2, x ^ 2 / 2) = 4 / 3 := by
  rw [intervalIntegral.integral_div, integral_pow]
  norm_num

/-- Markov's inequality at the actual stopped endpoint. A martingale
maximum, or independence of the hit event and the endpoint, is unnecessary. -/
theorem stopped_endpoint_tail {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {event : Set S} (meas : MeasurableSet event)
    {sq : S → ℝ} (hi : Integrable sq μ) (hn : 0 ≤ᵐ[μ] sq)
    {width bracket : ℝ} (hw : 0 < width) (hit : ∀ x ∈ event, width ^ 2 ≤ sq x)
    (variance : (∫ x, sq x ∂μ) ≤ bracket) :
    μ.real event ≤ bracket / width ^ 2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  have lower := setIntegral_mono_on (integrableOn_const (measure_ne_top μ event))
    hi.integrableOn meas hit
  rw [setIntegral_const, smul_eq_mul] at lower
  exact lower.trans ((setIntegral_le_integral hi hn).trans variance)

/-- Integrating a bounded probability with an inverse-square tail costs
two threshold widths. The function may vary arbitrarily with clearance. -/
theorem integrated_conditional_tail {f : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (integrable : IntegrableOn f (Ioi 0))
    (cap : ∀ x ∈ Ioc 0 w, f x ≤ 1)
    (tail : ∀ x ∈ Ioi w, f x ≤ w ^ 2 * x ^ (-2 : ℝ)) :
    (∫ x in Ioi 0, f x) ≤ 2 * w := by
  have h₁ : IntegrableOn f (Ioc 0 w) := integrable.mono_set fun _ h => h.1
  have h₂ : IntegrableOn f (Ioi w) := integrable.mono_set fun _ h => hw.trans h
  have small := setIntegral_mono_on h₁ (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc cap
  have far := setIntegral_mono_on h₂
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hw).const_mul (w ^ 2))
    measurableSet_Ioi tail
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hw.le,
    sub_zero] at small
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hw] at far
  norm_num [Real.rpow_neg_one] at far
  have cancel : w ^ 2 * w⁻¹ = w := by field_simp
  rw [cancel] at far
  have disj : Disjoint (Ioc 0 w) (Ioi w) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [← Ioc_union_Ioi_eq_Ioi hw.le, setIntegral_union disj measurableSet_Ioi h₁ h₂]
  linarith only [small, far]

/-- The projected loss in the true volume is dominated by the missing
outer volume plus the unsafe part of the enclosed round tube. -/
theorem normalized_shell {inside actual outside lost safe loss : ℝ}
    (positive : 0 < actual) (size : actual ≤ outside) (retained : 0 ≤ safe)
    (insideBound : inside - lost ≤ safe) (report : loss ≤ 1 - safe / actual) :
    loss ≤ 1 - inside / outside + lost / outside := by
  have hs := div_le_div_of_nonneg_left retained positive size
  have ho := div_le_div_of_nonneg_right insideBound (positive.trans_le size).le
  rw [sub_div] at ho
  linarith

/-- Explicit conservative 1.5-second loss fraction at 4 m scale. The input
momenta times c, kinetic energies and rest energies are all in keV. The
factor includes both endpoint gyroradii and the elastic-scattering width. -/
@[expose] def benchmark (factor pc ke rest : ℝ) : ℝ :=
  0.0004 + 2 / 2.72 * (factor * 1000 * pc / (4.999 * 299792458) +
    1.5 * (2000 * ke / (5 * 4000000000) + 1e-13 * 299792458 * pc / rest))

/-- Enclosures for 1.5 expected resets, and spherical pitch diffusion over
the same 1.5 deflection times. -/
theorem benchmark_factors :
    1 + π / 4 + (4 / 3 : ℝ) * 1.5 ≤ 3.7854 ∧
    1 + π / 4 + 2 * sqrt (2 * 1.5) ≤ 5.2496 := by
  have hs : sqrt (2 * 1.5 : ℝ) ≤ 1.7321 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  constructor <;> linarith only [Real.pi_lt_d4, hs]

/-- The input moments in the two scattering tables dominate the same
Jüttner envelopes that N-320 uses, with its original rest-energy ranges. -/
theorem benchmark_moments :
    let f := HotCoreThermalRetention.momentumCap
    let g := HotCoreThermalRetention.energyCap
    f 0 1875000 1877000 7504 1.129 < 8473 ∧ f 1 1875000 1877000 7504 1.505 < 11294 ∧
    f 0 2808000 2810000 9182 1.129 < 10367 ∧ f 1 2808000 2810000 9182 1.505 < 13820 ∧
    f 0 510 512 124 1.129 < 146.29 ∧ f 1 510 512 124 1.505 < 197.81 ∧
    g 0 1875000 1877000 < 22.51 ∧ g 1 1875000 1877000 < 37.51 ∧
    g 0 2808000 2810000 < 22.51 ∧ g 1 2808000 2810000 < 37.51 ∧
    g 0 510 512 < 23.6 ∧ g 1 510 512 < 39.6 := by
  norm_num [HotCoreThermalRetention.momentumCap, HotCoreThermalRetention.energyCap]

/-- Number and energy loss fractions in D, T, electron order for
Poisson isotropic resets at one inverse second. -/
theorem poisson_benchmark :
    benchmark 3.7854 8473 22.51 1875000 < 0.0162 ∧
    benchmark 3.7854 11294 37.51 1875000 < 0.0214 ∧
    benchmark 3.7854 10367 22.51 2808000 < 0.0197 ∧
    benchmark 3.7854 13820 37.51 2808000 < 0.0261 ∧
    benchmark 3.7854 146.29 23.6 510 < 0.00069 ∧
    benchmark 3.7854 197.81 39.6 510 < 0.00079 := by norm_num [benchmark]

/-- Corresponding bounds for continuous elastic angular diffusion, at
one inverse second in the generator (ν/2)Δ on the unit sphere. -/
theorem pitch_diffusion_benchmark :
    benchmark 5.2496 8473 22.51 1875000 < 0.0223 ∧
    benchmark 5.2496 11294 37.51 1875000 < 0.0296 ∧
    benchmark 5.2496 10367 22.51 2808000 < 0.0272 ∧
    benchmark 5.2496 13820 37.51 2808000 < 0.0361 ∧
    benchmark 5.2496 146.29 23.6 510 < 0.00079 ∧
    benchmark 5.2496 197.81 39.6 510 < 0.00093 := by norm_num [benchmark]

/-- Both elastic laws retain more than 90 percent by either weight even
at 12 inverse seconds for both ions and 10000 inverse seconds for electrons. -/
theorem higher_rate_benchmark :
    1 + π / 4 + 2 * sqrt (2 * 12 * 1.5) ≤ 13.7854 ∧
    1 + π / 4 + 2 * sqrt (2 * 10000 * 1.5) ≤ 348.2 ∧
    benchmark 13.7854 8473 22.51 1875000 < 0.058 ∧
    benchmark 13.7854 11294 37.51 1875000 < 0.077 ∧
    benchmark 13.7854 10367 22.51 2808000 < 0.071 ∧
    benchmark 13.7854 13820 37.51 2808000 < 0.094 ∧
    benchmark 348.2 146.29 23.6 510 < 0.026 ∧
    benchmark 348.2 197.81 39.6 510 < 0.035 := by
  have h₁ : sqrt (2 * 12 * 1.5 : ℝ) ≤ 6 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have h₂ : sqrt (2 * 10000 * 1.5 : ℝ) ≤ 173.207 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  refine ⟨by linarith only [Real.pi_lt_d4, h₁], by linarith only [Real.pi_lt_d4, h₂], ?_⟩
  norm_num [benchmark]

end PlasmaLean.Design.HotCoreScattering
