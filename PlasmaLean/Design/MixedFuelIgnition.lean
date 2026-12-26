/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InitialPressureSplit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Hot deuterons and cold tritons in the actual isobaric interpolation

N-382 bounds the cross reaction at the mixed launch independently of a
nonnegative common BGK frequency. Its spectral calculation reuses N-256's
outward rational Bosch–Hale panels. The spatial force comparison is the
interior Maxwell test of N-381.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MixedFuelIgnition
open MeasureTheory Set

/-- The radial cold-triton pressure alone puts over 99.9% of the true
cold population in the small-speed set used by the microscopic bound. -/
theorem slow_triton_fraction {lost : ℝ} (stress :
    7.525e21 * 4.99e-19 * lost ≤ 3 * 0.46) : lost < 0.001 := by linarith

/-- The classical relative energy lies in the declared covering range,
with a speed-ratio bound that holds for every angle of the slow target. -/
theorem relative_energy_panel {massRatio speedRatio : ℝ}
    (massLow : 0.598 ≤ massRatio) (massHigh : massRatio ≤ 0.602)
    (speedLow : 0.992 ≤ speedRatio) (speedHigh : speedRatio ≤ 1.008) :
    0.58 < massRatio * speedRatio ^ 2 ∧ massRatio * speedRatio ^ 2 < 0.62 := by
  have lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.992) speedLow 2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ speedRatio) speedHigh 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right massLow (sq_nonneg speedRatio)]
  · nlinarith [mul_le_mul_of_nonneg_right massHigh (sq_nonneg speedRatio)]

/-- Integrate a lower response uniform in the actual low-speed target.
The positive complement can be discarded without assumptions on its angles. -/
theorem cross_response {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (G : Set X) (meas : MeasurableSet G)
    (mass : 0.999 ≤ μ.real G) (rate : X → ℝ) (hi : Integrable rate μ)
    (nonneg : 0 ≤ᵐ[μ] rate)
    (conditional : ∀ᵐ x ∂μ, x ∈ G → 0.6506 ≤ rate x) :
    0.649 < ∫ x, rate x ∂μ := by
  have point : G.indicator (fun _ => (0.6506 : ℝ)) ≤ᵐ[μ] rate := by
    filter_upwards [nonneg, conditional] with x pos good
    by_cases hx : x ∈ G
    · simpa [hx] using good hx
    · simpa [hx] using pos
  have cmp := integral_mono_ae ((integrable_const _).indicator meas) hi point
  rw [integral_indicator_const _ meas, smul_eq_mul] at cmp
  linarith

/-- At the hot plateau the conservative relaxation vanishes. Counts are
in particles per cubic metre; the quoted thermal rate is in m³/s. -/
theorem hot_pressure_upper {slope : ℝ} (budget : slope ≤
    (2 / 3 : ℝ) * (5e19) ^ 2 * 1.602176634e-16 * 2.871108e-22 * 4110) :
    slope < 315102 := by linarith

/-- A positive cross contribution to the scalar pressure rate. The
per-event bound is for the kinetic *half trace* including the charged ash. -/
theorem normalized_cross_rate {x y S : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (rate : (2 / 3 : ℝ) * (5e19) ^ 2 * 1.602176634e-16 * 1e-22 *
      3013.9 * 0.649 * (x * y) ≤ S) :
    80480 * 0.649 * (x * y) ≤ S := by
  nlinarith [mul_nonneg hx hy]

/-- Absolute separation from either end of a mixture interval gives a
lower bound on the number of hot/cold cross pairs. -/
theorem mixture_product {χ a : ℝ} (low : a ≤ χ) (high : χ ≤ 1 - a) :
    a * (1 - a) ≤ χ * (1 - χ) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

/-- Ignition bounds across the broader transition and the midpoint band.
The factor 150.5 is the true cold/hot fuel density ratio. -/
theorem mixed_slope_floors {χ η S : ℝ} (low : 0.05 ≤ χ) (high : χ ≤ 0.95)
    (rare : η ≤ 0.01) (lower : 80480 * 0.649 * (150.5 * (1 - η) *
      (χ * (1 - χ))) ≤ S) :
    369650 < S ∧ (0.49 ≤ χ → χ ≤ 0.51 → 1944780 < S) := by
  have broad := mixture_product low (by linarith : χ ≤ 1 - 0.05)
  have factor := mul_nonneg (show 0 ≤ (1 - η) - 0.99 by linarith)
    (show 0 ≤ χ * (1 - χ) by nlinarith)
  constructor
  · nlinarith
  · intro h₁ h₂
    have mid := mixture_product h₁ (by linarith : χ ≤ 1 - 0.49)
    nlinarith

/-- A local alternative fuel loading with the same component spectra and
no negative source must stay below this number-density product to match
the pressure rate of the 15 keV core. -/
theorem product_ceiling {x y S : ℝ} (localRate : 80480 * 0.649 * (x * y) ≤ S)
    (core : S ≤ 315102) : x * y < 6.034 := by linarith

/-- Around equal mixing even the individual-direction alpha energy
bounds leave disjoint hot and mixed raw scalar-pressure rate intervals. -/
theorem emission_direction_gap {χ η hot mixed : ℝ} (low : 0.49 ≤ χ)
    (high : χ ≤ 0.51) (rare : η ≤ 0.01)
    (hotUpper : hot ≤ (2 / 3 : ℝ) * (5e19) ^ 2 * 1.602176634e-16 * 2.871108e-22 * 6700)
    (mixedLower : (2 / 3 : ℝ) * (5e19) ^ 2 * 1.602176634e-16 * 1e-22 *
      993.9 * 0.649 * (150.5 * (1 - η) * (χ * (1 - χ))) ≤ mixed) :
    hot < 513670 ∧ 641330 < mixed := by
  have mid := mixture_product low (by linarith : χ ≤ 1 - 0.49)
  have factor := mul_nonneg (show 0 ≤ (1 - η) - 0.99 by linarith)
    (show 0 ≤ χ * (1 - χ) by nlinarith)
  constructor <;> nlinarith

/-- With the actual mixture counts, 5% cold fraction suffices for the
matched temperature to be below 3.55 keV everywhere in the tested band. -/
theorem target_temperature_upper {χ θ : ℝ} (cold : 0.05 ≤ χ)
    (positive : 0 ≤ θ)
    (energy : 1.5 * (((1 - χ) * 2e20 + χ * 3.01e22) * 1.602176634e-16) * θ ≤
      3 * 480652.9902) : θ < 3.55 := by
  have count : 1.695e21 ≤ (1 - χ) * 2e20 + χ * 3.01e22 := by linarith
  have product := mul_le_mul_of_nonneg_right count positive
  nlinarith

/-- N-258's Jüttner mean bound is less than 1.514 times the common target
temperature on the complete 5%–95% mixture interval. -/
theorem thermal_energy_factor {m θ : ℝ} (mass : 510 ≤ m) (pos : 0 < θ)
    (temp : θ ≤ 3.55) :
    1.5 * θ + 15 * θ ^ 2 / (8 * m - 6 * θ) < 1.514 * θ := by
  have denom : 0 < 8 * m - 6 * θ := by linarith
  have unit : 15 * θ < 0.014 * (8 * m - 6 * θ) := by linarith
  have scale := mul_lt_mul_of_pos_right unit pos
  have term := (div_lt_iff₀ denom).mpr (show 15 * θ ^ 2 <
    (0.014 * θ) * (8 * m - 6 * θ) by nlinarith)
  linarith

/-- Every finite nonnegative common relaxation rate adds to the mixture's
reactive scalar-pressure source, including when the rate is switched off. -/
theorem nonnegative_bgk {p U gain χ ν : ℝ} (pressure : 0 < p) (cold : 0.05 ≤ χ)
    (energy : (1.5 * (1 - χ) + 2.996 * χ) * p ≤ U)
    (matched : U ≤ 1.514 * gain) (rate : 0 ≤ ν) :
    1.04 * p < gain ∧ 0 ≤ ν * (gain - p) := by
  have increase := mul_le_mul_of_nonneg_right cold pressure.le
  have improved : 1.04 * p < gain := by nlinarith
  exact ⟨improved, mul_nonneg rate (by nlinarith)⟩

open Filter Contract
open scoped Topology

/-- For a common equilibrium and transport witness, static balance would make the
interior probe vanish on operating slices arbitrarily close to ignition. Its measured
kinetic slopes and the weak magnetic stress increment rule this out. The three
observables are increments from their values at launch. -/
theorem no_robust_mixed_pulse {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (mixed core magnetic : E → PulseHistory (spec d θ).duration → ℝ → ℝ)
    (balance : ∀ e h, c.equilibrium d θ e → realizes d θ e h →
      ∃ᶠ t in 𝓝[>] (0 : ℝ), mixed e h t - core e h t + magnetic e h t = 0)
    (launch : ∀ e h, realizes d θ e h → ∃ (a b densityProduct : ℝ),
      37 ≤ densityProduct ∧ 80480 * 0.649 * densityProduct ≤ a ∧ b < 315102 ∧
      Tendsto (fun t => mixed e h t / t) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t => core e h t / t) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun t => magnetic e h t / t) (𝓝[>] 0) (𝓝 0)) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨e, h, he, _, same, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      robust θ admissible
  obtain ⟨a, b, densityProduct, dense, reaction, hot, hm, hc, hB⟩ := launch e h same
  have gap := InitialPressureSplit.interior_force_gap (mixed e h) (core e h) (magnetic e h)
    hm hc hB (by linarith : 479050 < a) hot
  apply balance e h he same
  filter_upwards [gap, self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  exact ne_of_gt (lt_trans (mul_pos (by norm_num) pos) ht)

end PlasmaLean.Design.MixedFuelIgnition
