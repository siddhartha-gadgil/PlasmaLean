/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FullBufferTracking
public import PlasmaLean.Design.AlphaRecoilIncidence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Transmitting the surviving fuel-free buffer shell

The interface test is the total variation of a kinetic surface source. The
finite-width test instead counts actual gross first impacts at the material.
-/

public section
noncomputable section
namespace PlasmaLean.Design.BufferTransmission

open MeasureTheory

/-- The actual unchanged buffer retains a positive proportion of the high
radial launch distribution throughout the controlled pulse. -/
theorem remaining_fraction {target hot : ℝ} (low : 959000 ≤ target)
    (requested : hot < 955137) :
    0.008 < (target - hot) / (target - 480652.9902) := by
  apply (lt_div_iff₀ (by linarith : 0 < target - 480652.9902)).mpr
  linarith

/-- Lower bound on the scalar pressure in the ultra-relativistic radial
launch cohort alone. -/
theorem tagged_pressure {p weight : ℝ} (survives : 0.008 ≤ weight)
    (retained : weight * 480652 ≤ p) : 3845 < p := by linarith

/-- The antisymmetric velocities exceed the moving-interface velocity on
average in total variation, for every normal interface speed. -/
theorem antipodal {v speed : ℝ} :
    2 * |v| ≤ |v - speed| + |-v - speed| := by
  have tri := abs_sub_le (v - speed) 0 (-v - speed)
  rw [sub_zero, zero_sub, abs_neg, show v - speed - (-v - speed) = 2 * v by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at tri
  exact tri

/-- The kinetic jump enforces identity of ordinary phase densities across
all transverse velocities of a moving interface. -/
theorem transparent_interface {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (left right normal : X → ℝ) (speed : ℝ)
    (surface : ∀ᵐ x ∂μ, (normal x - speed) * (right x - left x) = 0)
    (transverse : ∀ᵐ x ∂μ, normal x ≠ speed) : right =ᵐ[μ] left := by
  filter_upwards [surface, transverse] with x hx ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr ht))

/-- Normal-velocity measure on the outgoing cone and its antipodal union
for isotropic shell momenta. -/
theorem cone_weights :
    (∫ z in (0.8 : ℝ)..1, z / 2) = 0.09 ∧
    2 * (∫ z in (0.8 : ℝ)..1, z / 2) = 0.18 := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_id]
  norm_num

/-- The directional fraction of both field-parallel cones, with pitch
sine at most one tenth, is below this bound at any interface orientation. -/
theorem excluded_solid_angle : 1 - Real.sqrt (1 - (0.1 : ℝ) ^ 2) < 0.0051 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ 1 - (0.1 : ℝ) ^ 2)
  have pos := Real.sqrt_nonneg (1 - (0.1 : ℝ) ^ 2)
  nlinarith

/-- Unsigned interface source on crossing high momenta. This quantity
does not assert energy deposition on the material. -/
theorem jump_cost {p residual : ℝ} (old : 3845 ≤ p)
    (flux : 3 * (0.18 - 0.0051) * (0.999 * 299792458) * p ≤ residual) :
    6e11 < residual := by linarith

/-- The kinetic energy per momentum and the speed on the tagged shell
both exceed 0.999 times the speed of light. Ratios here use c=1. -/
theorem shell_kinematics {r mass total : ℝ} (m : 0 < mass) (cut : 1000 * mass ≤ r)
    (pos : 0 ≤ total) (shell : total ^ 2 = r ^ 2 + mass ^ 2) :
    0.999 * r ≤ total - mass ∧ 0.999 * total ≤ r := by
  have rp : 0 < r := by linarith
  have ge : r ≤ total := by nlinarith
  have sq := pow_le_pow_left₀ (show 0 ≤ 1000 * mass by positivity) cut 2
  constructor
  · linarith
  · by_contra! smaller
    have hs := pow_lt_pow_left₀ smaller rp.le (by norm_num : 2 ≠ 0)
    nlinarith

/-- The general geometric crossing criterion. A lower bound valid until
first hit contradicts a positive remaining distance at the flight horizon. -/
theorem travel_test {v a ω τ L remaining : ℝ}
    (reach : L < v * (a * τ - ω * τ ^ 2 / 2))
    (flight : v * (a * τ - ω * τ ^ 2 / 2) ≤ L - remaining) : remaining < 0 := by linarith

/-- Under the nominal field, cutoff and curvature estimates the outgoing
cone remains transverse and traverses 350 metres in under two microseconds. -/
theorem nominal_flight {time omega : ℝ} (age : 0 ≤ time) (gate : time ≤ 2e-6)
    (turn : omega ≤ 2e5) :
    0.39 < 0.8 - omega * time ∧
    350 < (0.999 * 299792458) * (0.8 * 2e-6 - omega * (2e-6) ^ 2 / 2) := by
  constructor
  · linarith only [gate, mul_le_mul_of_nonneg_right turn age]
  · linarith

/-- The incident energy budget compares the inner-surface area to the
material area. Both the finite gate and the two-microsecond delay are paid. -/
theorem counted_energy {p area sent : ℝ} (old : 3845 ≤ p) (jac : 0.93 ≤ area)
    (outgoing : area * (1.5 - 2e-6) * 3 * 0.09 * (0.999 * 299792458) * p ≤ sent) :
    4.33e11 < sent := by
  have prod := mul_le_mul jac old (by norm_num) (by linarith)
  nlinarith only [prod, outgoing]

/-- Two microseconds of tagged departures reach the material before four
microseconds have elapsed. The coverage is a fraction of material-normal
footpoints, and the lower area Jacobian is already included. -/
theorem early_fluence {fraction heat : ℝ} (covered : 0 ≤ fraction)
    (flux : fraction * (0.999 * 0.93 * 2e-6 * 3 * 0.09 *
      (0.999 * 299792458) * 3845) ≤ heat) : 577000 * fraction ≤ heat := by
  linarith

/-- The surviving proportion is averaged with particle incidence energy at
departure, permitting direction-, position- and time-dependent loss. -/
theorem required_attenuation {sent surviving heat : ℝ} (outgoing : 4.33e11 ≤ sent)
    (positive : 0 ≤ surviving) (arrival : surviving * sent ≤ heat)
    (cap : heat ≤ 900) : surviving < 2.1e-9 := by
  linarith only [mul_le_mul_of_nonneg_left outgoing positive, arrival, cap]

/-- The measured N285 peak wall heat flux dominates these physical first
incidences. Ordinary unit-rate propagation contradicts the pulse contract. -/
theorem no_thin_shell_pulse {V : NNReal} {h : Contract.PulseHistory 1.5}
    {sent surviving heat : ℝ} (outgoing : 4.33e11 ≤ sent) (survival : 0.999 ≤ surviving)
    (arrival : surviving * sent ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have budget := readout.trans (AlphaRecoilIncidence.wall_contract_budget meas met)
  linarith only [survival, required_attenuation outgoing (by linarith) arrival budget]

end PlasmaLean.Design.BufferTransmission
