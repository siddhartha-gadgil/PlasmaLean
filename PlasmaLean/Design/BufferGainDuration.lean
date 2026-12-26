/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferTransmission
import Mathlib.Tactic

/-! # Duration tests for a reacting core near a material wall

Fusion and startup are compared on the same absorbed-energy account. The
early material observation can then exclude longer gates on that same state.
N-408 gives the particle-transport and reaction inputs to these deductions.
-/

public section
noncomputable section
namespace PlasmaLean.Design.BufferGainDuration

open MeasureTheory PlasmaLean.Contract

/-- Burn up to breakeven stays in the first low-temperature rate bin until it
has burned the required fraction. Time is in seconds, the yield is in keV
per original pair, and the two inequalities refer to the first crossing. -/
theorem recovery_time {time burn : ℝ} (energy : 90 ≤ 17600 * burn)
    (clock : burn ≤ 0.0205 * time) : 0.2494 < time := by linarith

/-- An absorbed gain of 1.69 requires time in two successive rate bins. -/
theorem target_time {time first burn : ℝ} (energy : 1.69 * 90 ≤ 17600 * burn)
    (initial : 0.006 ≤ 0.0205 * first)
    (later : burn - 0.006 ≤ 0.0286 * (time - first)) : 0.385 < time := by linarith

/-- Even the more general bound which allows a reacting transition caps whole-device
fusion during four microseconds. The overlap has units of inverse cubic metres. -/
theorem short_overlap_gain {time overlap events energy : ℝ} (short : time ≤ 4e-6)
    (positive : 0 ≤ time) (fuel : overlap ≤ 6e22)
    (kernel : events ≤ 1.8e-21 * (overlap * time))
    (release : energy ≤ 17600 * events) : energy ≤ 0.08448 * 90 := by
  have product := mul_le_mul_of_nonneg_right fuel positive
  linarith

/-- A short pulse recovering even the minimum startup must have this much
time-averaged whole-device fuel overlap per initial hot pair. -/
theorem required_overlap {time overlap events : ℝ} (short : time ≤ 4e-6)
    (fuel : 0 ≤ overlap) (kernel : events ≤ 1.8e-21 * (overlap * time))
    (breakeven : 90 ≤ 17600 * events) : 7.10e23 < overlap := by
  have product := mul_le_mul_of_nonneg_left short fuel
  linarith

/-- A small emitting patch can exhaust the allowance averaged over the whole wall. -/
theorem early_wall_excess {coverage deposit wallLimit : ℝ} (area : 4.16e-9 ≤ coverage)
    (arrival : 577000 * coverage ≤ deposit) (cap : wallLimit ≤ 600) :
    4e-6 * wallLimit < deposit := by linarith

/-- The same pulse misses absorbed breakeven at every duration for which it
has the stated short-time fusion envelope and the early first-hit observation. -/
theorem no_operating_duration {s : PulseSpec} {h : PulseHistory s.duration}
    {target : ℝ} (hq : 0 < target) (breakeven : 1 ≤ target)
    (goal : s.goal = .absorbedGain target hq)
    (shortGain : s.duration < 4e-6 → h.fusion.total s.duration < (h.startupAbsorbed : ℝ))
    (wallLimit : (s.wallFluxLimit : ℝ) ≤ 600) {coverage : ℝ} (area : 4.16e-9 ≤ coverage)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (arrival : 4e-6 ≤ s.duration → 577000 * coverage ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  intro met
  by_cases long : 4e-6 ≤ s.duration
  · have gap := early_wall_excess area (arrival long) wallLimit
    have budget := met.wall_energy_interval (a := 0) (b := 4e-6) le_rfl (by norm_num) long
      (finite long)
    rw [sub_zero] at budget
    exact gap.not_ge budget
  · have gain := met
    unfold FinitePulsePerformance at gain
    rw [goal] at gain
    have bounds := gain.2
    change 0 ≤ _ ∧ 0 ≤ _ ∧ 0 < _ ∧ _ ≤ _ at bounds
    obtain ⟨_, aux, total, output⟩ := bounds
    have price := mul_le_mul_of_nonneg_right breakeven total.le
    linarith only [aux, output, price, shortGain (lt_of_not_ge long)]

/-- With an energy charge for the actual initial hot pairs, the early whole-device
fuel overlap and the measured wall cohort alone imply rejection. One unit is one
keV times the initial pair count expressed in joules. -/
theorem no_pulse_of_fuel_overlap {s : PulseSpec} {h : PulseHistory s.duration}
    {target unit : ℝ} (hq : 0 < target) (breakeven : 1 ≤ target)
    (goal : s.goal = .absorbedGain target hq) (paidUnit : 0 < unit)
    (startup : 90 * unit ≤ (h.startupAbsorbed : ℝ))
    (shortBurn : s.duration < 4e-6 → ∃ overlap events : ℝ, overlap ≤ 6e22 ∧
      events ≤ 1.8e-21 * (overlap * s.duration) ∧
      h.fusion.total s.duration ≤ (17600 * events) * unit)
    (wallLimit : (s.wallFluxLimit : ℝ) ≤ 600) {coverage : ℝ} (area : 4.16e-9 ≤ coverage)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (cohort : 4e-6 ≤ s.duration → coverage * (0.999 * 0.93 * 2e-6 * 3 * 0.09 *
      (0.999 * 299792458) * 3845) ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  apply no_operating_duration hq breakeven goal _ wallLimit area finite
    (fun long => BufferTransmission.early_fluence (by linarith only [area]) (cohort long))
  intro short
  obtain ⟨_, events, fuel, rate, bound⟩ := shortBurn short
  have ratio := short_overlap_gain short.le s.duration_pos.le fuel rate (le_refl (17600 * events))
  have loss : 17600 * events < 90 := ratio.trans_lt (by norm_num)
  exact (bound.trans_lt (mul_lt_mul_of_pos_right loss paidUnit)).trans_le startup



/-- The same duration test survives replacement of the peak wall limit by a
single allowance on the whole-gate average. The wall rate may itself be an area
average. Only positivity, integrability and the physical prefix event count enter. -/
theorem no_gain_with_average_wall {T released startup coverage : ℝ} (wall : PulseRate T)
    (horizon : T ≤ 1.5) (area : 0.0016 ≤ coverage)
    (nonnegative : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] wall.rate)
    (shortGain : T < 4e-6 → released < startup)
    (arrival : 4e-6 ≤ T → 565000 * coverage ≤ wall.total 4e-6) :
    ¬ (startup ≤ released ∧ wall.total T ≤ 600 * T) := by
  rintro ⟨gain, budget⟩
  by_cases long : 4e-6 ≤ T
  · have whole : wall.total 4e-6 ≤ wall.total T :=
      intervalIntegral.integral_mono_interval le_rfl (by norm_num) long nonnegative wall.integrable
    linarith only [arrival long, area, whole, budget, horizon]
  · exact (shortGain (lt_of_not_ge long)).not_ge gain

/-- The transmitting preparation fails the design contract if its specified
fuel and wall measurements hold for all realizations at one admissible input.
Other operating inputs and other candidates may have different realizations. -/
theorem no_robust_transmitting_buffer {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop) {d : D} {U : Set Θ}
    {θ : Θ} (input : θ ∈ U) {target : ℝ} (hq : 0 < target) (breakeven : 1 ≤ target)
    (goal : (spec d θ).goal = .absorbedGain target hq)
    (cap : ((spec d θ).wallFluxLimit : ℝ) ≤ 600) {coverage : ℝ} (area : 4.16e-9 ≤ coverage)
    (burn : ∀ e h, realizes d θ e h → (spec d θ).duration < 4e-6 →
      h.fusion.total (spec d θ).duration < (h.startupAbsorbed : ℝ))
    (trace : ∀ e h, realizes d θ e h → 4e-6 ≤ (spec d θ).duration →
      IntervalIntegrable h.wallHeatFlux volume 0 4e-6 ∧
      577000 * coverage ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  apply Bridge.DesignContracts.not_robust_withFinitePulse_of_rejection
    c spec kinetics realizes input
  intro e h _ _ _ actual _
  exact no_operating_duration hq breakeven goal (burn e h actual) cap area
    (fun long => (trace e h actual long).1) (fun long => (trace e h actual long).2)

end PlasmaLean.Design.BufferGainDuration
