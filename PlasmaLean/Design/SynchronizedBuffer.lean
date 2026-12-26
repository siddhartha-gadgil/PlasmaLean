/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InitialPressureSplit
public import PlasmaLean.Design.ReactiveFieldSlew

/-! # Pressure control by a nonreacting thermal buffer

Pressure uses Pa, time uses seconds and the cumulative collision rate is
dimensionless. The last estimates include charged ash even when species
temperature measurements omit it.
-/

public section
noncomputable section
namespace PlasmaLean.Design.SynchronizedBuffer

/-- Relaxation from the initial measured pressure toward the matched target. -/
@[expose] def pressure (target initial depth : ℝ) : ℝ :=
  target - (target - initial) * Real.exp (-depth)

/-- Cumulative scattering needed to reach a prescribed interior pressure. -/
@[expose] def matchingDepth (target initial requested : ℝ) : ℝ :=
  Real.log (target - initial) - Real.log (target - requested)

theorem pressure_of_matchingDepth {target initial requested : ℝ}
    (start : initial < target) (stop : requested < target) :
    pressure target initial (matchingDepth target initial requested) = requested := by
  unfold pressure matchingDepth
  rw [neg_sub, Real.exp_sub, Real.exp_log (sub_pos.mpr stop), Real.exp_log (sub_pos.mpr start)]
  field_simp
  ring

theorem matchingDepth_of_pressure {target initial depth : ℝ} (start : initial < target) :
    matchingDepth target initial (pressure target initial depth) = depth := by
  have hp := sub_pos.mpr start
  unfold matchingDepth pressure
  rw [sub_sub_cancel, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem control_rate {target initial t derivative : ℝ} {h : ℝ → ℝ}
    (below : h t < target) (hd : HasDerivAt h derivative t) :
    HasDerivAt (fun u => matchingDepth target initial (h u))
      (derivative / (target - h t)) t := by
  have sub := hd.const_sub target
  have log := sub.log (sub_pos.mpr below).ne'
  unfold matchingDepth
  convert log.const_sub (Real.log (target - initial)) using 1
  ring

/-- A finite nonnegative cumulative rate cannot reach its upper equilibrium. -/
theorem pressure_range {target initial depth : ℝ} (start : initial < target)
    (positive : 0 ≤ depth) : initial ≤ pressure target initial depth ∧
      pressure target initial depth < target := by
  have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr positive)
  have weight := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr start.le)
  have h := mul_pos (sub_pos.mpr start) (Real.exp_pos (-depth))
  unfold pressure
  constructor <;> linarith

/-- Bound on the hot-core pressure before the constructed tracking time. -/
theorem early_pressure_room {b U p : ℝ} (burn : b ≤ 0.09 * 0.23)
    (energy : U ≤ 91.7 + 4110 * b)
    (trace : p ≤ (2 / 3) * 5e19 * 1.602176634e-16 * U) : p < 946000 := by
  linarith

/-- Lower bound on the pressure slope when the matched target increases
and both fuel parents have a bounded loss frequency. -/
theorem early_positive_slope {t rate p target slope : ℝ} (age : t ∈ Set.Icc 0 0.23)
    (reacts : 0 < rate) (excess : p - target ≤ t * Real.exp (2.18 * t) * rate)
    (source : slope = target - p + rate) : 0 < slope := by
  have h := Real.add_one_le_exp (- (2.18 * t))
  rw [Real.exp_neg] at h
  have ep := Real.exp_pos (2.18 * t)
  have e := (le_div_iff₀ ep).mp (show 1 - 2.18 * t ≤ 1 / Real.exp (2.18 * t) by
    simpa [one_div, sub_eq_add_neg, add_comm] using h)
  have scale := mul_le_mul_of_nonneg_right (show 0.49 ≤ 1 - 2.18 * t by linarith [age.2]) ep.le
  have upper : Real.exp (2.18 * t) < 2.05 := by linarith
  have small : t * Real.exp (2.18 * t) < 1 := by
    have := mul_le_mul_of_nonneg_right age.2 ep.le
    linarith
  have hlt := mul_lt_mul_of_pos_right small reacts
  linarith

/-- Material thermometry constrains the counted pressure at the original
density, including when the two fuel populations lose particles to ash. -/
theorem nominal_wall_temperature {count pressurePa : ℝ} (density : count ≤ 3.01e22)
    (cold : pressurePa ≤ 100 * 1.602176634e-19 * count) : pressurePa < 482256 := by
  linarith

/-- Minimum density for a neutral singly ionized, tritium-free buffer at
the hot gate pressure and the stated species temperature ceilings. -/
theorem required_electron_density {n p : ℝ} (gate : 637000 < p)
    (cold : p ≤ 2 * n * (100 * 1.602176634e-19)) : 1.9879e22 < n := by linarith

/-- A measured upper bound on gross electron incidence limits the total
collision rate, with the kinetic trace comparison error included. -/
theorem depth_from_heat {L q : ℝ} (positive : 0 ≤ L)
    (gain : 7.8e11 * (1 - Real.exp (-L)) - 50 ≤ q) (cap : q ≤ 600) :
    L < 8.34e-10 := by
  have ex := Real.add_one_le_exp L
  have lo : 0 < 1 + L := by linarith
  have ei := one_div_le_one_div_of_le lo (show 1 + L ≤ Real.exp L by linarith)
  rw [Real.exp_neg, ← one_div] at gain
  have frac : (1 - 650 / 7.8e11 : ℝ) ≤ 1 / (1 + L) := by linarith
  have h := (le_div_iff₀ lo).mp frac
  linarith

/-- Every fuel pair that can react at the cold exterior consumes at
least one parent that has been scattered since the initially inactive
launch. The numbers on the right count births of such refreshed parents. -/
theorem events_le_refresh {events dLoss tLoss dGain tGain : ℝ}
    (tagged : events ≤ dLoss + tLoss) (dBudget : dLoss ≤ dGain)
    (tBudget : tLoss ≤ tGain) : events ≤ dGain + tGain := by linarith

theorem limited_ash {L b U : ℝ} (depth : L < 8.34e-10) (count : b ≤ 1.505e22 * L)
    (energy : U ≤ 6.7e6 * 1.602176634e-19 * b) : U < 14 := by linarith

/-- Interior harmonic scalar balance requires equal pressures. The second
and third assumptions allow independent Pa-scale allowances in transferring
the counts, measured thermal trace, retained ash and interior pressure. -/
theorem no_harmonic_gate {hot measured ash exterior : ℝ} (burn : 636000 < hot)
    (thermal : measured ≤ 483000) (ashCap : ash ≤ 14)
    (transfer : exterior ≤ measured + ash + 1000) : exterior < hot := by linarith

/-- The three measured species, scarce unmeasured ash and the two independent
trace and bulk comparison errors exclude the harmonic pressure identity. -/
theorem no_scheduled_gate {L q b U measured exterior hot : ℝ}
    (depth : 0 ≤ L) (gain : 7.8e11 * (1 - Real.exp (-L)) - 50 ≤ q)
    (material : q ≤ 600) (events : b ≤ 1.505e22 * L)
    (ash : U ≤ 6.7e6 * 1.602176634e-19 * b)
    (thermometers : measured ≤ 100 * 1.602176634e-19 * 3.01e22 + 700)
    (interior : exterior ≤ measured + U + 1000) (core : 636000 < hot) :
    exterior ≠ hot := by
  have optical := depth_from_heat depth gain material
  have ashBound := limited_ash optical events ash
  exact (no_harmonic_gate core (by linarith : measured ≤ 483000) ashBound.le interior).ne

end PlasmaLean.Design.SynchronizedBuffer
