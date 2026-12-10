/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PlasmaLean.Theory.Equilibrium.ToroidalTransverseVirial
import Mathlib.Tactic

/-! # Eventual intact neutron energy for any protected burn horizon

Suppose the credited deep source is spatially uniform and separated from
the hot plateau boundary by cT. Its two-ended first-flight budget divides
the neutron-energy-times-decay-length source by 2T. A cap on the source
per unit time therefore suffices even when the duration and burn fraction
are selected after following the pulse. Lengths are in light-seconds.
-/

public section
namespace PlasmaLean.Design.ProtectedNeutronYield

open MeasureTheory Set

/-- The conditional exit bound applies at each energy and direction, with
its own decay length. Integrating the kinetic energy against a birth measure
requires only a finite energy-times-flight-length moment. -/
theorem emitted_moment {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E ell survival : X → ℝ) {T share : ℝ}
    (hi : Integrable (fun x => E x * survival x) ν)
    (hm : Integrable (fun x => E x * ell x) ν)
    (positive : ∀ᵐ x ∂ν, 0 ≤ E x)
    (exit : ∀ᵐ x ∂ν, 2 * T * share * survival x ≤ (1 - share) * ell x) :
    2 * T * share * (∫ x, E x * survival x ∂ν) ≤
      (1 - share) * ∫ x, E x * ell x ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) (hm.const_mul _)
  filter_upwards [positive, exit] with x hx bound
  linarith only [mul_le_mul_of_nonneg_left bound hx]

/-- Collapse the time integral. The conversion from the moment rate to
expected deep energy has the cT flight envelope on every emission time. -/
theorem horizon_independent {T share κ : ℝ} (hT : 0 < T) (hf : share ≤ 1)
    (received moment : ℝ → ℝ)
    (hr : IntervalIntegrable received volume 0 T)
    (chords : ∀ s ∈ Icc 0 T, 2 * T * received s ≤ (1 - share) * moment s)
    (cap : ∀ s ∈ Icc 0 T, moment s ≤ κ) :
    2 * (∫ s in (0 : ℝ)..T, received s) ≤ (1 - share) * κ := by
  have point (s : ℝ) (hs : s ∈ Icc 0 T) := (chords s hs).trans
    (mul_le_mul_of_nonneg_left (cap s hs) (sub_nonneg.mpr hf))
  have integrated := intervalIntegral.integral_mono_on hT.le (hr.const_mul (2 * T))
    (intervalIntegrable_const (a := (0 : ℝ)) (b := T))
    (show ∀ s ∈ Icc 0 T, 2 * T * received s ≤ (1 - share) * κ from point)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at integrated
  apply le_of_mul_le_mul_left (a := T) _ hT
  linarith only [integrated]

/-- Spatial homogeneity and the two-ended chord budget give another
formulation for a device with a capped birth spectrum and a closed fuel
inventory. The burn fraction and duration disappear together. -/
theorem any_burn_fraction {T b f visible edge : ℝ}
    (hv : 0 ≤ visible) (rate : b ≤ 0.09 * T)
    (ends : 2 * T * visible ≤ 180 * (1 - f)) (outside : edge ≤ 1 - f) :
    b * visible + edge ≤ 9.1 * (1 - f) := by
  have cost := mul_le_mul_of_nonneg_right rate hv
  linarith only [cost, ends, outside]

/-- With initial 15 keV fuel and electrons and at least 99.73% of loaded
fuel protected, intact neutrons born up to the selected horizon cannot
repay the full thermal startup, even if *all* edge fuel reacts. -/
theorem nominal_cycle {f events credit : ℝ} (deep : 0.9973 ≤ f)
    (received : events ≤ 9.1 * (1 - f)) (income : credit ≤ 200 * 18 * events) :
    credit < 89 := by linarith only [deep, received, income]

/-- At a protected fraction of 99.9%, repaying 90 keV by raising density
alone would require over 2.96 times the nominal density. This is independent
of the chosen duration or burn fraction. -/
theorem required_density {f ratio credit : ℝ} (ratio_nonneg : 0 ≤ ratio) (deep : 0.999 ≤ f)
    (budget : credit ≤ 3600 * (1 - f) * (1 + 8.1 * ratio)) (startup : 90 ≤ credit) :
    2.96 < ratio := by
  have area : 3600 * (1 - f) ≤ 3.6 := by linarith
  have h := mul_le_mul_of_nonneg_right area (show 0 ≤ 1 + 8.1 * ratio by positivity)
  linarith only [budget, startup, h]

/-- Density adjustment cannot repair both the energy and field ceilings
in this support-free static vessel. The exterior pressure has been subtracted.
The specified core occupies at least 21% of the *whole* vessel. -/
theorem field_or_neutron_failure {f ratio credit δ μ fluxSq mean cap : ℝ}
    (ratio_nonneg : 0 ≤ ratio) (deep : 0.999 ≤ f)
    (budget : credit ≤ 3600 * (1 - f) * (1 + 8.1 * ratio)) (startup : 90 ≤ credit)
    (bend : δ ≤ 0.001) (mu : 0.00000125 ≤ μ) (flux : (4.999 : ℝ) ^ 2 ≤ fluxSq)
    (pressure : 0.21 * (480000 * ratio) ≤ mean) (hc : 0 ≤ cap)
    (virial : fluxSq + μ * (2 - δ) * mean ≤ (1 + δ) * cap) : (5.05 : ℝ) ^ 2 < cap := by
  have ratio_floor := required_density ratio_nonneg deep budget startup
  exact Equilibrium.ToroidalTransverseVirial.nominal_peak (by linarith only [bend])
    (by linarith only [mu]) flux
    (by linarith only [pressure, ratio_floor]) hc virial

end PlasmaLean.Design.ProtectedNeutronYield
