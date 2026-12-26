/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferEnergyDefect
import Mathlib.Tactic

/-! # Pressure-driven thermal gain on a material collar

The initial angular law is unrestricted. A scalar pressure balance prices the
BGK gain. Averaging at fixed speed over a sliding window cancels its flight time.
-/

public section
noncomputable section
namespace PlasmaLean.Design.PressureDrivenRefill

open Set MeasureTheory

/-- Matching the same energy at launch and in the zero-tilt target confines
the target pressure on both sides, independent of the distribution of angles. -/
theorem target_range {p P U : ℝ} (a : 1.5 * p ≤ U) (b : U ≤ 3 * p)
    (c : 1.5 * P ≤ U) (d : U ≤ 3 * P) : p / 2 ≤ P ∧ P ≤ 2 * p := by
  constructor <;> linarith

/-- An integrating-factor pressure comparison along the relevant clock implies
this much exposure. Supply is the increase of cumulative inward pressure flux. -/
theorem pressure_gain {start stop P survival supply : ℝ}
    (cap : P ≤ 2 * start) (attenuation : survival ≤ 1)
    (balance : stop ≤ survival * start + (1 - survival) * P + supply) :
    stop - start - supply ≤ (P / 2) * (1 - survival) := by
  nlinarith only [balance, mul_nonneg (sub_nonneg.mpr attenuation) (sub_nonneg.mpr cap)]

/-- The difference of two time translates has only first and last windows
left after time integration. A continuous extension of the gate history suffices. -/
theorem window_identity (g : ℝ → ℝ) (hc : Continuous g) (T d : ℝ) :
    (∫ t in d..T, g t - g (t - d)) =
      (∫ t in (T - d)..T, g t) - ∫ t in (0 : ℝ)..d, g t := by
  have shift : Continuous (fun t => g (t - d)) := hc.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) (shift.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_right, sub_self]
  have first := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) d) (hc.intervalIntegrable d T)
  have last := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) (T - d)) (hc.intervalIntegrable (T - d) T)
  linarith

/-- Lower bound from endpoint windows only; applied to actual pressure less
accumulated inward pressure supply. -/
theorem endpoint_difference (g : ℝ → ℝ) (hc : Continuous g) {T d lo hi : ℝ}
    (delay : 0 ≤ d) (early : ∀ t ∈ Icc 0 d, g t ≤ lo)
    (late : ∀ t ∈ Icc (T - d) T, hi ≤ g t) :
    (hi - lo) * d ≤ ∫ t in d..T, g t - g (t - d) := by
  rw [window_identity g hc]
  have first := intervalIntegral.integral_mono_on (μ := volume) delay (hc.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) early
  have last := intervalIntegral.integral_mono_on (μ := volume) (show T - d ≤ T by linarith)
    (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..) late
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at first last
  linarith

/-- Integrating the gain at one speed over the full gate pays only the
material depth. The Lorentz trajectory can have any number of elastic bounces. -/
theorem speed_window (g gain : ℝ → ℝ) (hc : Continuous g) {T d lo hi P v L : ℝ}
    (order : d ≤ T) (delay : 0 ≤ d) (speed : 0 ≤ v) (flight : v * d = L)
    (early : ∀ t ∈ Icc 0 d, g t ≤ lo) (late : ∀ t ∈ Icc (T - d) T, hi ≤ g t)
    (finite : IntervalIntegrable gain volume d T)
    (exposure : ∀ t ∈ Icc d T, g t - g (t - d) ≤ (P / 2) * gain t) :
    (hi - lo) * L ≤ (P / 2) * v * ∫ t in d..T, gain t := by
  have shift : Continuous (fun t => g (t - d)) := hc.comp (continuous_id.sub continuous_const)
  have comp := intervalIntegral.integral_mono_on order ((hc.sub shift).intervalIntegrable ..)
    (finite.const_mul (P / 2)) exposure
  rw [intervalIntegral.integral_const_mul] at comp
  have result := mul_le_mul_of_nonneg_left
    ((endpoint_difference g hc delay early late).trans comp) speed
  rw [← flight]
  linarith only [result]

/-- Integrate the per-speed bound over any positive radial measure. Its kinetic
weight already includes the target density. The quarter is the cosine mean. -/
theorem spectrum_fluence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K weightedHit : X → ℝ) {P L gap heat : ℝ} (pos : 0 < P)
    (length : 0 ≤ L) (growth : 0 ≤ gap) (energy : Integrable K μ)
    (hits : Integrable weightedHit μ)
    (perSpeed : ∀ᵐ x ∂μ, (gap * L) * K x ≤ (P / 2) * weightedHit x)
    (thermal : (3 / 4 : ℝ) * (149 / 150) * P ≤ ∫ x, K x ∂μ)
    (readout : (∫ x, weightedHit x ∂μ) / 4 ≤ heat) :
    (3 / 8 : ℝ) * (149 / 150) * gap * L ≤ heat := by
  have comp := integral_mono_ae (energy.const_mul (gap * L)) (hits.const_mul (P / 2)) perSpeed
  rw [integral_const_mul, integral_const_mul] at comp
  have floor := mul_le_mul_of_nonneg_left thermal (mul_nonneg growth length)
  have wall := mul_le_mul_of_nonneg_left readout pos.le
  apply le_of_mul_le_mul_left (a := P) _ pos
  linarith only [comp, floor, wall]

/-- Rejecting target electrons below one hundredth of the temperature loses at
most one hundred fiftieth of their scalar pressure. -/
theorem selected_energy {P slow fast K : ℝ} (sum : fast + slow = P / 2)
    (low : slow ≤ P / 300) (massShell : 1.5 * fast ≤ K) :
    (3 / 4 : ℝ) * (149 / 150) * P ≤ K := by linarith

/-- N392's lower half-trace estimate near the final time. -/
theorem terminal_pressure {t h : ℝ} (late : 1.5 - 4e-6 ≤ t)
    (core : (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 *
      (90 + 19.35 * t + 0.4 * t ^ 2) ≤ h) : 640000 < h := by
  have sq := sq_nonneg (t - 1.499996)
  nlinarith only [late, core, sq]

/-- N290's occupation bound, the target pressure range and the exact energy
conversion put a selected electron above 0.000074 eV even at maximal density. -/
theorem speed_inputs {n P theta K : ℝ} (packing : n ≤ 4e25 + 1.22e20 * 480653)
    (Pmin : 480652 / 2 ≤ P) (matched : P = 2 * n * theta * 1.602176634e-19)
    (warm : 0 ≤ theta) (selected : theta / 100 ≤ K) :
    n < 1e26 ∧ 0.000074 < K := by
  have small : n < 1e26 := by linarith only [packing]
  constructor
  · exact small
  · nlinarith only [matched, Pmin, selected,
      mul_nonneg (sub_nonneg.mpr small.le) warm]

/-- The mass-shell quadratic excludes speed 4000 m/s or less on the selected
radii, even at the arbitrary-count lower threshold. -/
theorem electron_speed {K gamma v : ℝ} (selected : 0.000074 < K)
    (rest : K ≤ (gamma - 1) * 510999) (sub : 0 ≤ v)
    (shell : (299792458 ^ 2 - v ^ 2) * gamma ^ 2 = (299792458 : ℝ) ^ 2) :
    4000 < v := by
  by_contra! slow
  have fastGamma : 1.000000000144 < gamma := by linarith
  have gs := pow_lt_pow_left₀ fastGamma (by norm_num) (by norm_num : 2 ≠ 0)
  have vs := pow_le_pow_left₀ sub slow 2
  nlinarith only [shell, mul_nonneg (sub_nonneg.mpr vs) (sq_nonneg gamma),
    mul_pos (show 0 < (299792458 : ℝ) ^ 2 - 4000 ^ 2 by norm_num) (sub_pos.mpr gs)]

/-- Operating over a sixteen millimetre layer forces appreciable inward
pressure-moment supply even with arbitrary initial angular distributions. -/
theorem import_required {supply heat : ℝ} (cap : heat ≤ 900)
    (floor : (3 / 8 : ℝ) * (149 / 150) * (159335 - supply) * 0.016 ≤ heat) :
    8328 < supply := by linarith

/-- Direct connection to the finite-pulse gate's peak material readout. -/
theorem no_operating_pulse {V : NNReal} {h : Contract.PulseHistory 1.5} {heat : ℝ}
    (floor : (3 / 8 : ℝ) * (149 / 150) * 159335 * 0.016 ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have cap := met.wall_energy_interval (a := 0) (b := 1.5)
    le_rfl (by norm_num) (by change (1.5 : ℝ) ≤ 1.5; rfl) meas
  change (∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t) ≤ (1.5 - 0) * 600 at cap
  linarith only [floor, readout, cap]

/-- Full nominal pulse exclusion from the scalar pressure balance on incident
clocks and a gross-trace observation. The measure can include the physical
patch and the incoming cosine-weighted hemisphere, both normalized to one. -/
theorem no_operating_of_arrival_clocks {V : NNReal} {h : Contract.PulseHistory 1.5}
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ → ℝ) (hc : Continuous p)
    (P heat : ℝ) (positive : 0 < P) (K v d hit : X → ℝ) (gain : X → ℝ → ℝ)
    (radius : ∀ x, 0 ≤ K x ∧ 0 ≤ v x ∧ 0 ≤ d x ∧ d x ≤ 4e-6 ∧ v x * d x = 0.016)
    (start : ∀ t ∈ Icc (0 : ℝ) 4e-6, p t ≤ 480665)
    (stop : ∀ t ∈ Icc (1.5 - 4e-6 : ℝ) 1.5, 640000 ≤ p t)
    (range : ∀ t ∈ Icc (0 : ℝ) 1.5, P ≤ 2 * p t)
    (finite : ∀ x, IntervalIntegrable (gain x) volume (d x) 1.5)
    (clock : ∀ x t, t ∈ Icc (d x) 1.5 → 0 ≤ gain x t ∧
      p t ≤ (1 - gain x t) * p (t - d x) + gain x t * P)
    (arrival : ∀ᵐ x ∂μ, K x * v x * (∫ t in (d x)..1.5, gain x t) ≤ hit x)
    (energies : Integrable K μ) (hits : Integrable hit μ)
    (retained : (3 / 4 : ℝ) * (149 / 150) * P ≤ ∫ x, K x ∂μ)
    (incidence : (∫ x, hit x ∂μ) / 4 ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  apply no_operating_pulse (heat := heat) _ readout meas
  apply spectrum_fluence μ K hit positive (by norm_num) (by norm_num)
    energies hits _ retained incidence
  filter_upwards [arrival] with x arrival_x
  obtain ⟨cost, speed, delay, window, flight⟩ := radius x
  have first (t) (ht : t ∈ Icc 0 (d x)) := start t ⟨ht.1, ht.2.trans window⟩
  have last (t) (ht : t ∈ Icc (1.5 - d x) 1.5) :=
    stop t ⟨by linarith only [ht.1, window], ht.2⟩
  have exposed (t) (ht : t ∈ Icc (d x) 1.5) :
      p t - p (t - d x) ≤ P / 2 * gain x t := by
    obtain ⟨gp, cmp⟩ := clock x t ht
    have cap := range (t - d x) ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2, delay]⟩
    have comp := pressure_gain (supply := 0) (survival := 1 - gain x t) cap (by linarith) (by
      simpa using cmp)
    simpa using comp
  have per := speed_window p (gain x) hc (by linarith only [window]) delay speed flight
    first last (finite x) exposed
  have weighted := mul_le_mul_of_nonneg_left per cost
  have trace := mul_le_mul_of_nonneg_left arrival_x (show 0 ≤ P / 2 by positivity)
  linarith only [weighted, trace]

end PlasmaLean.Design.PressureDrivenRefill
