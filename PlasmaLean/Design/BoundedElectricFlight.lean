/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferGainDuration

/-! # Electric work and the radial buffer's first material hits -/

public section
noncomputable section
namespace PlasmaLean.Design.BoundedElectricFlight

open MeasureTheory PlasmaLean.Contract

/-- SI impulse, direction and normal-rotation constants for the minimum
allowed launch momentum. The first two rates distinguish the pointwise
field test from the integrated-electric-exposure test. -/
theorem flight_constants :
    let c : ℝ := 299792458
    let m := 1000 * (5 / 10 ^ 27) * c
    let charge := 1.603 / 10 ^ 19
    charge * 200 < 0.0214 * m ∧
    charge * (10 ^ 8 + c * 5.2) / (0.978 * m) + c / 10 ^ 4 < 212000 ∧
    charge * 200 / (0.978 * m) < 0.023 ∧
    charge * c * 5.2 / (0.978 * m) + c / 10 ^ 4 < 201000 := by norm_num

/-- Work done during the flight cannot erase more than 2.2 percent of the
launch kinetic energy. This also allows positive work on the particle. -/
theorem energy_survives {launch arrival pc : ℝ} (nonnegative : 0 ≤ pc)
    (initial : 0.999 * pc ≤ launch) (work : launch - arrival ≤ 0.0214 * pc) :
    0.978 * launch ≤ arrival := by linarith

/-- The diminished momentum still has ultrarelativistic speed, and the
kinetic energy is at least 977 rest energies. Units in this lemma use c=1. -/
theorem shell_after_work {p mass energy : ℝ} (positive : 0 < mass)
    (cut : 978 * mass ≤ p) (future : 0 ≤ energy)
    (onShell : energy ^ 2 = p ^ 2 + mass ^ 2) :
    0.999 * energy ≤ p ∧ 977 * mass ≤ energy - mass := by
  have pp : 0 < p := by linarith
  have high : p ≤ energy := by nlinarith
  constructor
  · by_contra! no
    have s := pow_lt_pow_left₀ no pp.le (by norm_num : 2 ≠ 0)
    have t := pow_le_pow_left₀ (by linarith : 0 ≤ 978 * mass) cut 2
    nlinarith
  · linarith

/-- The constant field bounds suffice using a linear estimate on the
outward projection. -/
theorem peak_geometry :
    (0.375 : ℝ) < 0.8 - 212000 * 2e-6 ∧
    352 < 0.999 * (299792458 : ℝ) * (0.8 * 2e-6 - 212000 * (2e-6)^2 / 2) := by
  norm_num

/-- A short electric impulse can occur arbitrarily early on the branch.
The direction cosine is bounded below by a linear function of its angle
on the full admissible angular interval. -/
theorem angle_linear {angle : ℝ} (positive : 0 ≤ angle) (small : angle ≤ 0.425) :
    0.8 - 0.8125 * angle ≤ 0.8 - 0.6 * angle - angle ^ 2 / 2 := by
  have := mul_le_mul_of_nonneg_left small positive
  nlinarith

/-- The measured L¹ electric impulse gives the stronger 370 m travel
bound via the spherical triangle inequality. -/
theorem impulse_geometry :
    (0.023 : ℝ) + 201000 * 2e-6 ≤ 0.425 ∧
    0.45 < (0.8 : ℝ) - 0.8125 * 0.425 ∧
    370 < 0.999 * (299792458 : ℝ) *
      ((0.8 - 0.8125 * 0.023) * 2e-6 - 0.8125 * 201000 * (2e-6)^2 / 2) := by
  norm_num

/-- The good, surviving fraction is weighted by its actual initial
kinetic-energy flux. It can be small even when the coverage is full. -/
theorem full_gate_fraction {effective heat : ℝ}
    (firstHits : effective * (0.978 * 4.33e11) ≤ heat) (cap : heat ≤ 900) :
    effective < 2.13e-9 := by linarith

/-- For the nominal unit loss rate on the good cohort, small coverage
or a small good fraction is necessary. -/
theorem required_exceptional_fraction {areaGood effective : ℝ}
    (nominal : 0.999 * areaGood ≤ effective) (cap : effective < 2.13e-9) :
    areaGood < 2.14e-9 := by linarith


/-- First hits on an energy-weighted admissible fraction already reject
the nominal 1.5-second peak-wall operating specification. -/
theorem no_nominal_pulse {V : NNReal} {h : PulseHistory 1.5}
    {effective areaGood heat : ℝ} (good : 2.14e-9 ≤ areaGood)
    (survival : 0.999 * areaGood ≤ effective)
    (firstHits : effective * (0.978 * 4.33e11) ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (finite : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro performance
  have cap := readout.trans (AlphaRecoilIncidence.wall_contract_budget finite performance)
  exact (required_exceptional_fraction survival (full_gate_fraction firstHits cap)).not_ge good

/-- The true initial area Jacobian, cone flux, work and nominal survival
still leave this much energy by the first four microseconds. -/
theorem early_deposit {areaGood heat : ℝ} (positive : 0 ≤ areaGood)
    (firstHits : areaGood * (0.978 * 0.999 * 0.93 * 2e-6 * 3 * 0.09 *
      (0.999 * 299792458) * 3845) ≤ heat) : 565000 * areaGood ≤ heat := by
  linarith

/-- The actual prefix wall record and the original short-time energy
accounts reject the native operating specification at any duration. -/
theorem no_duration {s : PulseSpec} {h : PulseHistory s.duration}
    {target areaGood : ℝ} (hq : 0 < target) (unity : 1 ≤ target)
    (goal : s.goal = .absorbedGain target hq)
    (shortGain : s.duration < 4e-6 → h.fusion.total s.duration < (h.startupAbsorbed : ℝ))
    (wallLimit : (s.wallFluxLimit : ℝ) ≤ 600) (area : 4.25e-9 ≤ areaGood)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (physical : 4e-6 ≤ s.duration → 565000 * areaGood ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  apply BufferGainDuration.no_operating_duration hq unity goal shortGain wallLimit
    (coverage := 565000 * areaGood / 577000) (by linarith) finite
  intro long
  linarith only [physical long]

/-- The whole-device fuel overlap test supplies the short-duration
condition from the paid hot-pair inventory on the same device. -/
theorem no_duration_of_overlap {s : PulseSpec} {h : PulseHistory s.duration}
    {target unit areaGood : ℝ} (hq : 0 < target) (unity : 1 ≤ target)
    (goal : s.goal = .absorbedGain target hq) (paid : 0 < unit)
    (startup : 90 * unit ≤ (h.startupAbsorbed : ℝ))
    (shortBurn : s.duration < 4e-6 → ∃ overlap events : ℝ, overlap ≤ 6e22 ∧
      events ≤ 1.8e-21 * (overlap * s.duration) ∧
      h.fusion.total s.duration ≤ (17600 * events) * unit)
    (wallLimit : (s.wallFluxLimit : ℝ) ≤ 600) (area : 4.25e-9 ≤ areaGood)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (physical : 4e-6 ≤ s.duration → 565000 * areaGood ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  apply no_duration hq unity goal _ wallLimit area finite physical
  intro short
  obtain ⟨_, events, fuel, rate, output⟩ := shortBurn short
  have fraction := BufferGainDuration.short_overlap_gain short.le s.duration_pos.le
    fuel rate (le_refl (17600 * events))
  have loss : 17600 * events < 90 := fraction.trans_lt (by norm_num)
  exact (output.trans_lt (mul_lt_mul_of_pos_right loss paid)).trans_le startup

/-- A second flight estimate for a measured early radial pressure above
Lorentz factor 1.8, with the same 100 MV/m peak electric field. -/
theorem moderate_tail_flight :
    (1.76e11 : ℝ) * 1e8 * 1e-12 / 299792458 < 0.059 ∧
    (1.76e11 : ℝ) * 1e8 / (1.43 * 299792458) + 1.76e11 * 5.2 / 1.74 +
      299792458 * 100 < 6e11 ∧
    120e-6 < 0.81 * (299792458 : ℝ) * (0.8 * 1e-12 - 6e11 * (1e-12)^2 / 2) ∧
    1 < (0.97 : ℝ) * 0.925 * 0.999 * 1e-12 * 3 * 0.09 * 0.53 * 299792458 * 26500 := by
  norm_num

end PlasmaLean.Design.BoundedElectricFlight
