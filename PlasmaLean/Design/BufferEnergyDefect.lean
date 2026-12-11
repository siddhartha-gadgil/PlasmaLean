/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferGainDuration
public import PlasmaLean.Design.BufferTransmission
import Mathlib.Tactic

/-! # Pressure headroom forces a relativistic component in a conservative buffer

No fixed launch support, density or mixture weights enter the pressure split.
The geometric consequences use first departures of the actual radial state.
-/

public section
noncomputable section
namespace PlasmaLean.Design.BufferEnergyDefect

open Set MeasureTheory

/-- The defect per unit raw scalar pressure is (3/2)(γ-1)/(γ+1).
The polynomial identity also includes particles at rest. -/
theorem mass_shell_defect {γ m kinetic trace : ℝ} (pos : 0 < γ)
    (K : kinetic = m * (γ - 1)) (raw : trace = m * (γ - 1 / γ)) :
    (kinetic - trace / 2) * (γ + 1) = (γ - 1) * trace / 2 := by
  rw [K, raw]
  field_simp
  ring

/-- The slow part of the distribution has a smaller defect-to-pressure
ratio for every Lorentz threshold at least one. -/
theorem slow_ratio {γ cutoff : ℝ} (pos : 1 ≤ γ) (slow : γ ≤ cutoff) :
    (γ - 1) / (γ + 1) ≤ (cutoff - 1) / (cutoff + 1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- Integrate the pointwise pressure split over a possibly multi-species
momentum space. The fast integrand is pressure on the high-energy part. -/
theorem defect_sum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ratio : ℝ} (defect pressure fast : X → ℝ) (hd : Integrable defect μ)
    (hp : Integrable pressure μ) (hf : Integrable fast μ)
    (bound : ∀ᵐ x ∂μ, defect x ≤ ratio * (pressure x - fast x) + 1.5 * fast x) :
    (∫ x, defect x ∂μ) ≤ ratio * ((∫ x, pressure x ∂μ) - ∫ x, fast x ∂μ) +
      1.5 * ∫ x, fast x ∂μ := by
  have slow : Integrable (fun x => ratio * (pressure x - fast x)) μ := (hp.sub hf).const_mul ratio
  have quick : Integrable (fun x => 1.5 * fast x) μ := hf.const_mul 1.5
  calc
    _ ≤ ∫ x, ratio * (pressure x - fast x) + 1.5 * fast x ∂μ :=
      integral_mono_ae hd (slow.add quick) bound
    _ = _ := by
      rw [integral_add slow quick, integral_const_mul, integral_const_mul, integral_sub hp hf]

/-- Every later pressure floor puts a lower bound on the earlier pressure
carried by particles at or above the chosen Lorentz factor. -/
theorem forced_fast_pressure {cutoff U now later fast : ℝ} (valid : 1 ≤ cutoff)
    (headroom : 1.5 * later ≤ U)
    (defect : U - 1.5 * now ≤
      1.5 * ((cutoff - 1) / (cutoff + 1) * (now - fast) + fast)) :
    (cutoff + 1) / 2 * later - cutoff * now ≤ fast := by
  have cp : 0 < cutoff + 1 := by linarith
  have d := mul_le_mul_of_nonneg_right defect cp.le
  have e := mul_le_mul_of_nonneg_right headroom cp.le
  field_simp at d
  nlinarith

/-- Particle kinetic energy from the rest energy and the Lorentz factor.
The phase variable may include a species index. -/
@[expose] def shellEnergy {X : Type*} (rest gamma : X → ℝ) (x : X) : ℝ :=
  rest x * (gamma x - 1)

/-- One third of the raw momentum-velocity trace of the same particle. -/
@[expose] def shellPressure {X : Type*} (rest gamma : X → ℝ) (x : X) : ℝ :=
  rest x * (gamma x - 1 / gamma x) / 3

/-- A nonnegative distribution on the massive relativistic shell always
carries at least three halves of its integrated raw scalar pressure in energy. -/
theorem mass_shell_energy_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rest gamma : X → ℝ) (hm : ∀ x, 0 ≤ rest x) (hγ : ∀ x, 1 ≤ gamma x)
    (energy : Integrable (shellEnergy rest gamma) μ)
    (pressure : Integrable (shellPressure rest gamma) μ) :
    1.5 * (∫ x, shellPressure rest gamma x ∂μ) ≤ ∫ x, shellEnergy rest gamma x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (pressure.const_mul _) energy
  filter_upwards with x
  have pos : 0 < gamma x := by linarith only [hγ x]
  have identity : shellEnergy rest gamma x - 1.5 * shellPressure rest gamma x =
      rest x * (gamma x - 1) ^ 2 / (2 * gamma x) := by
    unfold shellEnergy shellPressure
    field_simp
    ring
  have nonneg := div_nonneg (mul_nonneg (hm x) (sq_nonneg (gamma x - 1)))
    (by positivity : 0 ≤ 2 * gamma x)
  linarith only [identity, nonneg]

/-- Restricting the early measure to its actual measurable Lorentz-factor
superlevel controls the stated signed combination of its two moments. -/
theorem fast_pressure_superlevel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (rest gamma : X → ℝ) (hm : ∀ x, 0 ≤ rest x) (hγ : ∀ x, 1 ≤ gamma x)
    {cutoff : ℝ} (valid : 1 ≤ cutoff) (meas : MeasurableSet {x | cutoff ≤ gamma x})
    (energy : Integrable (shellEnergy rest gamma) μ)
    (pressure : Integrable (shellPressure rest gamma) μ) :
    (cutoff + 1) / 3 * (∫ x, shellEnergy rest gamma x ∂μ) -
      cutoff * (∫ x, shellPressure rest gamma x ∂μ) ≤
      ∫ x in {x | cutoff ≤ gamma x}, shellPressure rest gamma x ∂μ := by
  rw [← integral_indicator meas, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (energy.const_mul _) (pressure.const_mul _)]
  apply integral_mono_ae ((energy.const_mul _).sub (pressure.const_mul _)) (pressure.indicator meas)
  filter_upwards with x
  have pos : 0 < gamma x := by linarith only [hγ x]
  have pref : 0 ≤ rest x * (gamma x - 1) := mul_nonneg (hm x) (by linarith only [hγ x])
  have denom : 0 < 3 * gamma x := by positivity
  have residual : (cutoff + 1) / 3 * shellEnergy rest gamma x -
      cutoff * shellPressure rest gamma x =
      rest x * (gamma x - 1) * (gamma x - cutoff) / (3 * gamma x) := by
    unfold shellEnergy shellPressure
    field_simp
    ring
  change (cutoff + 1) / 3 * shellEnergy rest gamma x - cutoff * shellPressure rest gamma x ≤ _
  rw [residual]
  by_cases high : cutoff ≤ gamma x
  · rw [indicator_of_mem (show x ∈ {y | cutoff ≤ gamma y} from high)]
    have identity : shellPressure rest gamma x =
        rest x * (gamma x - 1) * (gamma x + 1) / (3 * gamma x) := by
      unfold shellPressure
      field_simp
      ring
    rw [identity]
    apply div_le_div_of_nonneg_right _ denom.le
    exact mul_le_mul_of_nonneg_left (by linarith only [valid]) pref
  · rw [indicator_of_notMem (show x ∉ {y | cutoff ≤ gamma y} from high)]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos pref (by linarith only [lt_of_not_ge high])) denom.le

/-- Fast pressure of the earlier of two arbitrary nonnegative particle
measures, with the signed change of their actual kinetic energies. Their phase
spaces, species and particle numbers may differ. -/
theorem two_measure_fast_pressure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (before : Measure X) (after : Measure Y) (m₀ g₀ : X → ℝ) (m₁ g₁ : Y → ℝ)
    (hm₀ : ∀ x, 0 ≤ m₀ x) (hg₀ : ∀ x, 1 ≤ g₀ x)
    (hm₁ : ∀ y, 0 ≤ m₁ y) (hg₁ : ∀ y, 1 ≤ g₁ y)
    {cutoff : ℝ} (hc : 1 ≤ cutoff) (set : MeasurableSet {x | cutoff ≤ g₀ x})
    (e₀ : Integrable (shellEnergy m₀ g₀) before) (p₀ : Integrable (shellPressure m₀ g₀) before)
    (e₁ : Integrable (shellEnergy m₁ g₁) after) (p₁ : Integrable (shellPressure m₁ g₁) after) :
    (cutoff + 1) / 2 * (∫ y, shellPressure m₁ g₁ y ∂after) -
      cutoff * (∫ x, shellPressure m₀ g₀ x ∂before) -
      (cutoff + 1) / 3 * ((∫ y, shellEnergy m₁ g₁ y ∂after) - ∫ x, shellEnergy m₀ g₀ x ∂before) ≤
      ∫ x in {x | cutoff ≤ g₀ x}, shellPressure m₀ g₀ x ∂before := by
  have first := fast_pressure_superlevel before m₀ g₀ hm₀ hg₀ hc set e₀ p₀
  have last := mass_shell_energy_floor after m₁ g₁ hm₁ hg₁ e₁ p₁
  have price := mul_le_mul_of_nonneg_left last (show 0 ≤ (cutoff + 1) / 3 by linarith)
  linarith only [first, price]

/-- When the two populations have the same kinetic energy, only their actual
scalar pressures enter the high-energy tail requirement. -/
theorem conserved_measure_fast_pressure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (before : Measure X) (after : Measure Y) (m₀ g₀ : X → ℝ) (m₁ g₁ : Y → ℝ)
    (hm₀ : ∀ x, 0 ≤ m₀ x) (hg₀ : ∀ x, 1 ≤ g₀ x)
    (hm₁ : ∀ y, 0 ≤ m₁ y) (hg₁ : ∀ y, 1 ≤ g₁ y)
    {cutoff : ℝ} (hc : 1 ≤ cutoff) (set : MeasurableSet {x | cutoff ≤ g₀ x})
    (e₀ : Integrable (shellEnergy m₀ g₀) before) (p₀ : Integrable (shellPressure m₀ g₀) before)
    (e₁ : Integrable (shellEnergy m₁ g₁) after) (p₁ : Integrable (shellPressure m₁ g₁) after)
    (same : (∫ y, shellEnergy m₁ g₁ y ∂after) = ∫ x, shellEnergy m₀ g₀ x ∂before) :
    (cutoff + 1) / 2 * (∫ y, shellPressure m₁ g₁ y ∂after) -
      cutoff * (∫ x, shellPressure m₀ g₀ x ∂before) ≤
      ∫ x in {x | cutoff ≤ g₀ x}, shellPressure m₀ g₀ x ∂before := by
  have h := two_measure_fast_pressure before after m₀ g₀ m₁ g₁
    hm₀ hg₀ hm₁ hg₁ hc set e₀ p₀ e₁ p₁
  simpa only [same, sub_self, mul_zero, sub_zero] using h

/-- The nominal pressure through the first four microseconds follows from the
global microscopic burn ceiling and the retained electron defect. -/
theorem early_pressure {t b halfTrace pressure : ℝ} (early : t ≤ 4e-6)
    (clock : b ≤ 0.0341 * t) (energy : halfTrace ≤ 90.001 + 3562 * b)
    (measured : pressure = (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 * halfTrace) :
    pressure < 480665 := by linarith

/-- Two simultaneous cuts use different parts of the same physical
distribution. The quoted pressure floor is in Pa in each case. -/
theorem two_cuts {now later p13 p18 : ℝ} (early : now ≤ 480665)
    (future : 637000 ≤ later) (cut13 : 1.15 * later - 1.3 * now ≤ p13)
    (cut18 : 1.4 * later - 1.8 * now ≤ p18) :
    107000 < p13 ∧ 26500 < p18 := by constructor <;> linarith

/-- A 636 kPa headroom test alone still costs over 106 kPa of fast pressure
at the lower of the two Lorentz cuts. -/
theorem weaker_headroom {now later fast : ℝ} (early : now ≤ 480665)
    (future : 636000 ≤ later) (split : 1.15 * later - 1.3 * now ≤ fast) :
    106000 < fast := by linarith

/-- If no launch particle exceeds γ=1.3, net kinetic energy must be
imported to reach the nominal late pressure. The mean is over 1.5 seconds. -/
theorem imported_energy {initial later gain : ℝ} (launch : initial ≤ 480653)
    (future : 637000 ≤ later)
    (balance : 1.5 * later ≤ 3 * 1.3 / 2.3 * initial + gain) :
    140479 < gain ∧ 93650 < gain / 1.5 := by
  have paid : 140479 < gain := by linarith
  refine ⟨paid, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.5)).mpr ?_⟩
  linarith only [paid]

/-- Lower speed fraction and kinetic energy per unit momentum follow from
the two relativistic ratios at a Lorentz cutoff. -/
theorem kinetic_floor {γ cutoff v k vmin kmin : ℝ} (valid : 1 ≤ cutoff)
    (high : cutoff ≤ γ) (speed : 0 ≤ v) (ratio : 0 ≤ k)
    (vshell : (1 - v ^ 2) * γ ^ 2 = 1)
    (kshell : k ^ 2 * (γ + 1) = γ - 1)
    (vcut : vmin ^ 2 * cutoff ^ 2 ≤ cutoff ^ 2 - 1)
    (kcut : kmin ^ 2 * (cutoff + 1) ≤ cutoff - 1) :
    vmin ≤ v ∧ kmin ≤ k := by
  have cp : 0 < cutoff := by linarith
  have gp : 0 < γ := by linarith
  have sq := pow_le_pow_left₀ cp.le high 2
  have vc : vmin ^ 2 ≤ 1 := by
    by_contra! large
    nlinarith only [vcut, mul_pos (sub_pos.mpr large) (sq_pos_of_pos cp)]
  have kc : kmin ^ 2 ≤ 1 := by
    by_contra! large
    nlinarith only [kcut, mul_pos (sub_pos.mpr large) (by linarith : 0 < cutoff + 1)]
  constructor
  · by_contra! small
    have ord := pow_lt_pow_left₀ small speed (by norm_num : 2 ≠ 0)
    nlinarith only [vshell, vcut, mul_nonneg (sub_nonneg.mpr vc) (sub_nonneg.mpr sq),
      mul_pos (sub_pos.mpr ord) (sq_pos_of_pos gp)]
  · by_contra! small
    have ord := pow_lt_pow_left₀ small ratio (by norm_num : 2 ≠ 0)
    nlinarith only [kshell, kcut, mul_nonneg (sub_nonneg.mpr kc) (sub_nonneg.mpr high),
      mul_pos (sub_pos.mpr ord) (by linarith : 0 < γ + 1)]

/-- The least-rigid electron determines the guaranteed reach at 5.2 T and
inverse radius 100 per metre. -/
theorem physical_windows :
    (1.76e11 : ℝ) * 5.2 / 1.3 + 3e8 * 100 < 7.35e11 ∧
    (0.63 * 299792458 : ℝ) * (0.8 * 1e-12 - 7.35e11 * (1e-12) ^ 2 / 2) > 80e-6 ∧
    (1.76e11 : ℝ) * 5.2 / 1.8 + 3e8 * 100 < 5.4e11 ∧
    (0.83 * 299792458 : ℝ) * (0.97 * 1.7e-12 - 5.4e11 * (1.7e-12) ^ 2 / 2) > 210e-6 := by
  norm_num

/-- The nominal flux lower bounds use the one-way cosine integral of a
radial population on its indicated normal cap. -/
theorem radial_flux {p13 p18 : ℝ} (lo : 107000 ≤ p13) (hi : 26500 ≤ p18) :
    3.11e12 < (3 / 4 : ℝ) * (1 - 0.8 ^ 2) * (0.36 * 299792458) * p13 ∧
    1.86e11 < (3 / 4 : ℝ) * (1 - 0.97 ^ 2) * (0.53 * 299792458) * p18 := by
  constructor <;> linarith

/-- Divide the complete early first-hit budget by the isotropized spectrum's
departing energy. The product contains coverage, angular change and survival. -/
theorem angular_price {product heat : ℝ}
    (arrival : product * (0.98 * 2e-6 * 3.11e12) ≤ heat)
    (budget : heat ≤ 600 * (2e-6 + 1e-12)) : product < 2e-10 := by linarith

/-- Even the first picosecond of radial departures forces more than three
joules per square metre to arrive by the second picosecond. -/
theorem radial_fluence {heat : ℝ}
    (arrival : 0.999 * 0.98 * 1e-12 * 3.11e12 ≤ heat) : 3 < heat := by linarith

/-- A tighter cone on the more relativistic subset excludes the same
operating point through a thicker 210-micrometre transition. -/
theorem thicker_fluence {heat : ℝ}
    (arrival : 0.999 * 0.95 * 1e-12 * 1.86e11 ≤ heat) : 0.17 < heat := by linarith

/-- The integral of the same actual peak wall flux over a 2.7 ps prefix is
incompatible with the measured first arrivals in the thicker layer test. -/
theorem no_operating_pulse {V : NNReal} {h : Contract.PulseHistory 1.5} {heat : ℝ}
    (arrival : 0.999 * 0.95 * 1e-12 * 1.86e11 ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..2.7e-12, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 2.7e-12) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have cap := met.wall_energy_interval (a := 0) (b := 2.7e-12)
    le_rfl (by norm_num) (by change (2.7e-12 : ℝ) ≤ 1.5; norm_num) meas
  change (∫ t in (0 : ℝ)..2.7e-12, h.wallHeatFlux t) ≤ (2.7e-12 - 0) * 600 at cap
  linarith only [thicker_fluence arrival, readout, cap]

/-- Fixed launch energy and the early tracked pressure supply the 210 μm
cohort even on a shortened shot. With the N408 whole-device fuel-overlap
hypotheses this excludes every duration for the same prepared assembly. -/
theorem no_prepared_duration {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {target unit coverage : ℝ} (hq : 0 < target) (breakeven : 1 ≤ target)
    (goal : s.goal = .absorbedGain target hq) (paidUnit : 0 < unit)
    (startup : 90 * unit ≤ (h.startupAbsorbed : ℝ))
    (shortBurn : s.duration < 4e-6 → ∃ overlap events : ℝ, overlap ≤ 6e22 ∧
      events ≤ 1.8e-21 * (overlap * s.duration) ∧
      h.fusion.total s.duration ≤ (17600 * events) * unit)
    (wallLimit : (s.wallFluxLimit : ℝ) ≤ 600) (area : 4.16e-9 ≤ coverage)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (arrivals : 4e-6 ≤ s.duration → coverage * (0.999 * 0.95 * 3.5e-6 * 1.86e11) ≤
      ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ Contract.FinitePulsePerformance s h := by
  apply BufferGainDuration.no_pulse_of_fuel_overlap hq breakeven goal paidUnit
    startup shortBurn wallLimit area finite
  intro long
  exact (mul_le_mul_of_nonneg_left (by norm_num) (by linarith only [area])).trans (arrivals long)

end PlasmaLean.Design.BufferEnergyDefect
