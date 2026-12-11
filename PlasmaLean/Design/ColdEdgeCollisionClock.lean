/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.SpatialElectronShielding
public import PlasmaLean.Theory.Contract.FinitePulse
import Mathlib.Tactic

/-! # Short flights from a measured thermal source in a cold edge -/

public section
namespace PlasmaLean.Design.ColdEdgeCollisionClock

open Real

/-- A lower optical depth buys a source fraction without a rate ceiling.
This estimate saturates at one with arbitrarily many collisions. -/
theorem filled_fraction {A x : ℝ} (hx : 0 ≤ x) (depth : x ≤ A) :
    x / (1 + x) ≤ 1 - exp (-A) := by
  have pos : 0 < 1 + x := by linarith
  have e : 1 + x ≤ exp A := by linarith only [depth, add_one_le_exp A]
  have upper : exp (-A) ≤ (1 + x)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ pos e
  apply (div_le_iff₀ pos).mpr
  have h := mul_le_mul_of_nonneg_right upper pos.le
  rw [inv_mul_cancel₀ pos.ne'] at h
  linarith

/-- The kinetic energy here is at most the quadratic reference energy.
Maximum path length controls distance to the material even through reflections. -/
theorem shell_speed {v m p : ℝ} (mass : 9.10e-31 ≤ m)
    (relativistic : m ^ 2 * v ^ 2 ≤ p ^ 2)
    (cap : p ^ 2 ≤ 2 * m * 160 * 1.602176634e-19) : v < 7.6e6 := by
  have pos : 0 < m := by linarith
  have upper : m * v ^ 2 ≤ 2 * 160 * 1.602176634e-19 := by
    apply le_of_mul_le_mul_left (a := m) _ pos
    nlinarith only [relativistic, cap]
  have lower := mul_le_mul_of_nonneg_right mass (sq_nonneg v)
  nlinarith only [upper, lower]

theorem path_lengths : (7.6e6 : ℝ) * 2.6e-12 < 20e-6 ∧ (7.6e6 : ℝ) * 1e-13 < 0.8e-6 := by
  norm_num

/-- NRL single-ion benchmark with density in cm⁻³ and temperature in eV.
The effective BGK frequency is a separate physical model input. -/
theorem reference_rate {n θ logΛ ν : ℝ} (density : 1e16 ≤ n) (temperature : 0 < θ)
    (cap : θ ≤ 600) (logFloor : 1 ≤ logΛ)
    (rate : ν * (θ * sqrt θ) = 2.91e-6 * n * logΛ) : 1.97e6 < ν := by
  have root : sqrt θ ≤ 24.5 := by
    nlinarith only [sq_sqrt temperature.le, cap, sqrt_nonneg θ]
  have temp := mul_le_mul cap root (sqrt_nonneg θ) (by norm_num)
  have stock := mul_le_mul density logFloor (by norm_num) (by linarith : 0 ≤ n)
  by_contra! h
  have product := mul_le_mul h temp (mul_nonneg temperature.le (sqrt_nonneg θ)) (by norm_num)
  linarith only [rate, stock, product]

/-- When the populated radial shell is present on all backward paths,
the actual outgoing half-cosine gives the one-way thermal power. -/
theorem one_percent_power {Q gain : ℝ}
    (injected : (19700 * 2.6e-12 : ℝ) / (1 + 19700 * 2.6e-12) ≤ gain)
    (trace : (9700 * 5.2e6 / 4) * gain ≤ Q) : 645 < Q := by linarith

theorem benchmark_power {Q gain : ℝ}
    (injected : (1.97e6 * 2.6e-12 : ℝ) / (1 + 1.97e6 * 2.6e-12) ≤ gain)
    (trace : (9700 * 5.2e6 / 4) * gain ≤ Q) : 64580 < Q := by linarith

theorem submicrometre_power {Q gain : ℝ}
    (injected : (1.97e6 * 1e-13 : ℝ) / (1 + 1.97e6 * 1e-13) ≤ gain)
    (trace : (9700 * 5.2e6 / 4) * gain ≤ Q) : 2480 < Q := by linarith

/-- Credit zero at all times before the first usable lookback and integrate
the subsequent material power on the originally declared device clock. -/
theorem finite_wall_fluence {fluence : ℝ}
    (exposure : 645 * (1.5 - 2.6e-12) ≤ fluence) : 967 < fluence ∧ 900 < fluence := by
  constructor <;> linarith

/-- A common lower fraction of the benchmark in the repeated-return regime
is constrained by the volume-time measurement even when inlet flux is free. -/
theorem repeated_multiplier {fraction : ℝ}
    (meanCap : min (fraction * 1.97e6) 1 < 0.000039) : fraction < 2e-11 := by
  rcases lt_or_ge (fraction * 1.97e6) 1 with h | h
  · rw [min_eq_left h.le] at meanCap
    linarith
  · rw [min_eq_right h] at meanCap
    norm_num at meanCap

/-- This fraction uses the shell's incoming energy-flux measure on material
and time after the lookback. No volume average or return count enters. -/
theorem detector_fraction {fraction fluence : ℝ}
    (trace : 64580 * (1.5 - 2.6e-12) * fraction ≤ fluence) (cap : fluence ≤ 900) :
    fraction < 0.0093 := by linarith

/-- Reject the native performance record at any observed time after the
short flight, using its own wall readout, rate exposure and operating cap. -/
theorem no_cold_edge_pulse {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {t A gain : ℝ} (onGate : t ∈ Set.Icc 0 s.duration)
    (optical : 19700 * 2.6e-12 ≤ A) (source : 1 - exp (-A) ≤ gain)
    (trace : (9700 * 5.2e6 / 4) * gain ≤ h.wallHeatFlux t) (cap : (s.wallFluxLimit : ℝ) ≤ 600) :
    ¬ Contract.FinitePulsePerformance s h := by
  have exposure := (filled_fraction (by norm_num : (0 : ℝ) ≤ 19700 * 2.6e-12) optical).trans source
  have power := one_percent_power exposure trace
  intro valid
  have maxPower := (valid.maintained.2.wall t onGate).2.2.trans cap
  linarith

end PlasmaLean.Design.ColdEdgeCollisionClock
