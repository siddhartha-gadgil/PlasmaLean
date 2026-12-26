/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.SpatialCollar
public import PlasmaLean.Design.GyrophaseDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Gross incidence and total exterior pressure on the finite operating gate

In the two-beam reference, the surviving fast gas retains its original
energy per particle. The first-refresh count controls the energy in every
other population together, including newly born helium.
-/

public section
noncomputable section
namespace PlasmaLean.Design.IntegratedIncidence
open MeasureTheory Set

/-- All energies and pressures are in SI units; burns are events per cubic metre. -/
theorem reference_pressure {f coldU fastU fastP burned restU pressure : ℝ}
    (hf : 0 ≤ f) (fastPos : 0 ≤ fastP) (fastCap : fastP ≤ 480652.9902)
    (cold : coldU ≤ 1.38) (fast : fastU ≤ 3 * 480652.9902)
    (tag : burned ≤ 1.505e22 * f)
    (energy : restU + (1 - f) * fastU ≤ coldU + fastU + 6.7e6 * 1.602176634e-19 * burned)
    (stress : pressure ≤ (1 - f) * fastP + (2 / 3) * restU) :
    pressure ≤ 480652.9902 + 0.92 + 1.08e10 * f := by
  have released := mul_le_mul_of_nonneg_left fast hf
  nlinarith only [energy, stress, tag, cold, fastCap, released, mul_nonneg hf fastPos, hf]

/-- Averaging over the wall, over the gate, or over their probability product preserves
the same affine pressure estimate. The constant includes the gas-side transfer error. -/
theorem mean_pressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {p f : X → ℝ} (hp : Integrable p μ) (hf : Integrable f μ)
    (transfer : ∀ᵐ x ∂μ, p x ≤ 481654 + 1.08e10 * f x) :
    (∫ x, p x ∂μ) ≤ 481654 + 1.08e10 * ∫ x, f x ∂μ := by
  have rhs := (integrable_const (μ := μ) (481654 : ℝ)).add (hf.const_mul 1.08e10)
  have bound := integral_mono_ae hp rhs transfer
  change (∫ x, p x ∂μ) ≤ ∫ x, 481654 + 1.08e10 * f x ∂μ at bound
  simpa only [integral_add (integrable_const _) (hf.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul] using bound

theorem gate_gap {hot outer f : ℝ} (core : 559750 < hot)
    (dose : f < 1.04e-11) (wall : outer ≤ 481654 + 1.08e10 * f) :
    outer < 481655 ∧ 78095 < hot - outer := by constructor <;> linarith

/-- The unnormalized clock integral bounds every monotone tail. -/
theorem tail_budget {f : ℝ → ℝ} {t : ℝ} (age : t ∈ Icc 0 1.5)
    (mono : MonotoneOn f (Icc 0 1.5)) (pos : ∀ s ∈ Icc 0 1.5, 0 ≤ f s)
    (cap : (∫ s in (0 : ℝ)..1.5, f s) ≤ 1.56e-11) :
    (1.5 - t) * f t ≤ 1.56e-11 := by
  have before : Icc 0 t ⊆ Icc 0 (1.5 : ℝ) := Icc_subset_Icc_right age.2
  have after : Icc t 1.5 ⊆ Icc 0 (1.5 : ℝ) := Icc_subset_Icc_left age.1
  have h₁ := (show MonotoneOn f (uIcc 0 t) by
    rw [uIcc_of_le age.1]; exact mono.mono before).intervalIntegrable (μ := volume)
  have h₂ := (show MonotoneOn f (uIcc t 1.5) by
    rw [uIcc_of_le age.2]; exact mono.mono after).intervalIntegrable (μ := volume)
  have head := intervalIntegral.integral_nonneg (μ := volume) age.1
    (fun s hs => pos s (before hs))
  have tail := intervalIntegral.integral_mono_on (μ := volume) age.2
    (f := fun _ => f t) (g := f) (intervalIntegrable_const) h₂
    (fun s hs => mono age (after hs) hs.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at tail
  linarith [intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- A rectangular subinterval turns the monotone tail budget into a uniform pressure gap. -/
theorem interval_gap {t lo hi f outer hot base margin : ℝ} (tlo : lo ≤ t) (thi : t ≤ hi)
    (start : 0 ≤ lo) (stop : hi < 1.5) (pos : 0 ≤ f)
    (dose : (1.5 - t) * f ≤ 1.56e-11) (wall : outer ≤ base + 1.08e10 * f)
    (core : (2 / 3) * 5e19 * 1.602176634e-16 * (90 + 19.35 * t + 0.4 * t ^ 2) ≤ hot)
    (room : base + 1.08e10 * (1.56e-11 / (1.5 - hi)) + margin <
      (2 / 3) * 5e19 * 1.602176634e-16 * (90 + 19.35 * lo + 0.4 * lo ^ 2)) :
    margin < hot - outer := by
  have rate : f ≤ 1.56e-11 / (1.5 - hi) := by
    apply (le_div_iff₀ (sub_pos.mpr stop)).2
    nlinarith only [dose, mul_nonneg (sub_nonneg.mpr thi) pos]
  have square := pow_le_pow_left₀ start tlo 2
  linarith only [rate, wall, core, room, square, tlo]

/-- The original material input allows at most an initial 9.7 milliseconds and a
terminal 1.1 microseconds outside this strict unit-pressure discrepancy. -/
theorem operating_window {t f outer hot : ℝ} (age : t ∈ Icc 0.0097 1.4999989)
    (pos : 0 ≤ f) (dose : (1.5 - t) * f ≤ 1.56e-11)
    (wall : outer ≤ 481654 + 1.08e10 * f)
    (core : (2 / 3) * 5e19 * 1.602176634e-16 * (90 + 19.35 * t + 0.4 * t ^ 2) ≤ hot) :
    1 < hot - outer := by
  by_cases early : t ≤ 0.75
  · exact interval_gap age.1 early (by norm_num) (by norm_num) pos dose wall core (by norm_num)
  by_cases middle : t ≤ 1.49
  · exact interval_gap (le_of_not_ge early) middle (by norm_num) (by norm_num)
      pos dose wall core (by norm_num)
  exact interval_gap (le_of_not_ge middle) age.2 (by norm_num) (by norm_num)
    pos dose wall core (by norm_num)

/-- A 50 kPa permitted difference still rules out nearly a full second. -/
theorem tolerance_window {t f outer hot : ℝ} (age : t ∈ Icc 0.5 1.499998)
    (pos : 0 ≤ f) (dose : (1.5 - t) * f ≤ 1.56e-11)
    (wall : outer ≤ 481654 + 1.08e10 * f)
    (core : (2 / 3) * 5e19 * 1.602176634e-16 * (90 + 19.35 * t + 0.4 * t ^ 2) ≤ hot) :
    50000 < hot - outer := by
  by_cases early : t ≤ 1.49
  · exact interval_gap age.1 early (by norm_num) (by norm_num) pos dose wall core (by norm_num)
  exact interval_gap (le_of_not_ge early) age.2 (by norm_num) (by norm_num)
    pos dose wall core (by norm_num)

/-- Choosing a tighter gas-side transfer error of one pascal extends the
discrepancy toward launch without changing the electron power measurement. -/
theorem tight_transfer_window {t f outer hot : ℝ} (age : t ∈ Icc 0.000025 1.4999989)
    (pos : 0 ≤ f) (dose : (1.5 - t) * f ≤ 1.56e-11)
    (wall : outer ≤ 480655 + 1.08e10 * f)
    (core : (2 / 3) * 5e19 * 1.602176634e-16 * (90 + 19.35 * t + 0.4 * t ^ 2) ≤ hot) :
    0.3 < hot - outer := by
  by_cases early : t ≤ 0.75
  · exact interval_gap age.1 early (by norm_num) (by norm_num) pos dose wall core (by norm_num)
  by_cases middle : t ≤ 1.49
  · exact interval_gap (le_of_not_ge early) middle (by norm_num) (by norm_num)
      pos dose wall core (by norm_num)
  exact interval_gap (le_of_not_ge middle) age.2 (by norm_num) (by norm_num)
    pos dose wall core (by norm_num)

end PlasmaLean.Design.IntegratedIncidence
