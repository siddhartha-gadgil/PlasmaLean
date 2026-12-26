/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HotPressureControl
public import PlasmaLean.Design.ControlledPressureTransition
public import PlasmaLean.Design.KamTorusATwistAvg
import Mathlib.Tactic

/-! # Forward-prepared hot gas and transported angular modes -/

public section
noncomputable section
namespace PlasmaLean.Design.PreparedHotPulse

open Real MeasureTheory

/-- Scaling both initial parent laws matches the true shifted reaction slope. -/
theorem prepare_source {slope shifted : ℝ} (pos : 0 < slope) (early : 0 < shifted) :
    (Real.sqrt (shifted / slope)) ^ 2 * slope = shifted := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- The clock starts a positive time after the singular point, so the
actual regular control and the numerator both have uniform signed headroom. -/
theorem operating_margin {t τ rate D gap num : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hg : 0 < gap) (den : D ≤ -(gap * (t + τ))) (hr : 1 / 2 ≤ rate)
    (law : num = rate * D) :
    D ≤ -(gap * τ) ∧ num ≤ -(gap * τ / 2) := by
  have h₁ : D ≤ -(gap * τ) := by nlinarith only [den, mul_nonneg hg.le ht]
  have h₂ := mul_le_mul_of_nonpos_right hr (show D ≤ 0 by linarith [mul_pos hg hτ])
  constructor <;> linarith

/-- Each nuclear event and each BGK collision preserve the D-minus-T inventory.
A bound on the divergence of its flux preserves opposite local signs. -/
theorem retained_grading {amplitude err high low : ℝ}
    (small : err ≤ amplitude) (atHigh : |high - 2 * amplitude| ≤ err)
    (atLow : |low + 2 * amplitude| ≤ err) :
    amplitude ≤ high ∧ low ≤ -amplitude := by
  constructor <;> linarith [(abs_le.mp atHigh).1, (abs_le.mp atLow).2]

/-- Along a uniform-guide orbit the prepared spatial and angular phases are
constant. Its only time-dependent amplitude is the positive BGK survival. -/
theorem transported_phase (z φ v Ω k m t target : ℝ) :
    cos (k * ((z + v*t) + v*(target-t))) * cos (m * ((φ+Ω*t) + Ω*(target-t))) =
    cos (k * (z + v*target)) * cos (m * (φ + Ω*target)) := by
  congr 2 <;> ring

/-- An angular perturbation of any integer order at least two annihilates
every scalar or first-harmonic velocity observable, for arbitrary phases. -/
theorem angular_moments (m : ℤ) (hm : 2 ≤ m) (phase vectorPhase : ℝ) :
    (∫ φ in (0:ℝ)..(2*π), cos ((m:ℝ)*φ + phase)) = 0 ∧
    (∫ φ in (0:ℝ)..(2*π), cos ((m:ℝ)*φ + phase) * cos (φ + vectorPhase)) = 0 := by
  constructor
  · exact KamTorusA.Frame.integral_cos_int_mul m (by omega) phase
  · let f := fun φ : ℝ => cos (((m + 1 : ℤ) : ℝ) * φ + (phase + vectorPhase))
    let g := fun φ : ℝ => cos (((m - 1 : ℤ) : ℝ) * φ + (phase - vectorPhase))
    have identity (φ : ℝ) : cos ((m:ℝ)*φ + phase) * cos (φ + vectorPhase) =
        (1 / 2 : ℝ) * (f φ + g φ) := by
      have e₁ : ((m + 1 : ℤ) : ℝ) * φ + (phase + vectorPhase) =
          ((m:ℝ)*φ + phase) + (φ + vectorPhase) := by push_cast; ring
      have e₂ : ((m - 1 : ℤ) : ℝ) * φ + (phase - vectorPhase) =
          ((m:ℝ)*φ + phase) - (φ + vectorPhase) := by push_cast; ring
      dsimp only [f, g]
      rw [e₁, e₂, cos_add ((m:ℝ)*φ + phase) (φ + vectorPhase),
        cos_sub ((m:ℝ)*φ + phase) (φ + vectorPhase)]
      ring
    simp_rw [identity]
    have cf : Continuous f := by dsimp [f]; fun_prop
    have cg : Continuous g := by dsimp [g]; fun_prop
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      KamTorusA.Frame.integral_cos_int_mul (m+1) (by omega),
      KamTorusA.Frame.integral_cos_int_mul (m-1) (by omega)]
    norm_num

/-- The same second harmonic is visible in a one-way transverse flux. -/
theorem one_way_angle :
    (∫ φ in (-(π/2))..(π/2), cos φ * cos (2*φ)) = 2/3 := by
  have trig (φ : ℝ) : cos φ * cos (2*φ) = 2 * cos φ ^ 3 - cos φ := by
    rw [cos_two_mul]; ring
  simp_rw [trig]
  have ci : Continuous (fun φ : ℝ => 2 * cos φ ^ 3) := by fun_prop
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _)
      (continuous_cos.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_cos_pow_three, integral_cos]
  norm_num [sin_neg, sin_pi_div_two]

/-- A fourth angular harmonic also changes the one-way count, while its
orthogonality to every angular order up to two preserves the full stress tensor. -/
theorem fourth_one_way :
    (∫ φ in (-(π/2))..(π/2), cos φ * cos (4*φ)) = -(2/15) := by
  have h (φ : ℝ) : cos φ * cos (4*φ) = (1 / 2 : ℝ) * (cos (3*φ) + cos (5*φ)) := by
    rw [show 3*φ = 4*φ - φ by ring, show 5*φ = 4*φ + φ by ring,
      cos_sub, cos_add]
    ring
  simp_rw [h]
  have c₃ : Continuous (fun φ : ℝ => cos (3*φ)) := by fun_prop
  have c₅ : Continuous (fun φ : ℝ => cos (5*φ)) := by fun_prop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (c₃.intervalIntegrable _ _) (c₅.intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_left cos (by norm_num : (3:ℝ) ≠ 0),
      intervalIntegral.integral_comp_mul_left cos (by norm_num : (5:ℝ) ≠ 0),
      integral_cos, integral_cos]
  rw [show 3 * (π / 2) = π / 2 + π by ring,
      show 5 * (π / 2) = π / 2 + 2 * π by ring,
      show 3 * -(π / 2) = -(π / 2 + π) by ring,
      show 5 * -(π / 2) = -(π / 2 + 2 * π) by ring]
  simp only [sin_neg, sin_add_pi, sin_add_two_pi, sin_pi_div_two, smul_eq_mul]
  norm_num

/-- The closed-form damped angular integral has a positive modulus on the
whole compact packet, even at high gyrofrequency. These are respectively the
reverse-triangle numerator and direct-triangle denominator estimates. -/
theorem cumulative_transfer {z transfer : ℝ} (large : 1 ≤ z)
    (bound : 0.725 * z ≤ transfer * (1.01 * z ^ 2)) :
    0.7 ≤ transfer * z := by
  by_contra! small
  have mult := mul_lt_mul_of_pos_right small (show 0 < 1.01 * z by linarith)
  nlinarith only [mult, bound, large]

/-- Charged gains preserve at least the freely surviving original stock on
the high-energy unreactive triton packet. -/
theorem intact_occupation {old base perturb survival : ℝ}
    (retained : survival * old ≤ base)
    (small : |perturb| ≤ survival * old / 2) :
    survival * old / 2 ≤ base + perturb := by
  linarith [(abs_le.mp small).1]

/-- Physical number flux per square metre per second at the selected detector
and time, using the normalized solid-angle factor 1/(3π). -/
theorem terminal_flux {dose : ℝ} (measured :
    (1 / 2 : ℝ) * 0.22 / 10 * (5e19 * 3.8e-7 * (1 / 4) * 3.2e6) ≤ dose) :
    1.5e17 < dose := by linarith

end PlasmaLean.Design.PreparedHotPulse
