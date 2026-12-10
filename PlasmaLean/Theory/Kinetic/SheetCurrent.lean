/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# Carrier energy required to maintain a plasma current sheet over a pulse

Apply weak Maxwell–Ampère on a spatial test supported around one interface and
integrate over a finite time interval. The test can distinguish two opposing sheets.
The formulas admit a magnetic-field approximation error and an electric displacement
term from the two endpoints. Spatial localization and the Maxwell law are inputs.
-/

public section
namespace PlasmaLean.SheetCurrent

open MeasureTheory Filter Topology

/-- For the number measure of carriers on species, time, space and velocity, the two
factors can be a charge-weighted test divided by the square root of mass, and a
projected velocity multiplied by the square root of mass. This allows signed currents. -/
theorem carrier_moment {X : Type*} [MeasurableSpace X] {ν : Measure X} (u v : X → ℝ)
    (hu : Integrable (fun i => u i ^ 2) ν) (hv : Integrable (fun i => v i ^ 2) ν)
    (huv : Integrable (fun i => u i * v i) ν) :
    (∫ i, u i * v i ∂ν) ^ 2 ≤ (∫ i, u i ^ 2 ∂ν) * (∫ i, v i ^ 2 ∂ν) := by
  have h (x : ℝ) : 0 ≤ (∫ i, u i ^ 2 ∂ν) * (x * x) +
      (-2 * (∫ i, u i * v i ∂ν)) * x + (∫ i, v i ^ 2 ∂ν) := by
    have hpos (i : X) : 0 ≤ (x * x) * u i ^ 2 + (-2 * x) * (u i * v i) + v i ^ 2 := by
      nlinarith only [sq_nonneg (x * u i - v i)]
    have hInt := integral_nonneg_of_ae (μ := ν) (Filter.Eventually.of_forall hpos)
    have hfirst : Integrable (fun i => x * x * u i ^ 2 + (-2 * x) * (u i * v i)) ν :=
      (hu.const_mul (x * x)).add (huv.const_mul (-2 * x))
    rw [integral_add hfirst hv,
      integral_add (hu.const_mul (x * x)) (huv.const_mul (-2 * x)),
      integral_const_mul, integral_const_mul] at hInt
    linarith only [hInt]
  have hdisc := discrim_le_zero h
  unfold discrim at hdisc
  linarith only [hdisc]

/-- The part of the required current impulse left over after field-error and electric
endpoint allowances must be supported by the carrier population and its energy. -/
theorem pulse_current_cost {T sheet fieldError drift displacement weight energy : ℝ}
    (hAmpere : T * sheet ≤ fieldError + drift + displacement)
    (hmoment : drift ^ 2 ≤ weight * (2 * energy)) :
    max 0 (T * sheet - fieldError - displacement) ^ 2 ≤ weight * (2 * energy) := by
  by_cases h : 0 ≤ T * sheet - fieldError - displacement
  · rw [max_eq_right h]
    exact (pow_le_pow_left₀ h (by linarith only [hAmpere]) 2).trans hmoment
  · rw [max_eq_left (le_of_not_ge h), zero_pow (by norm_num : 2 ≠ 0)]
    exact (sq_nonneg drift).trans hmoment

/-- Tests fixed on one sheet and supported in successively smaller neighborhoods
detect a constant current jump on every positive pulse. Ordinary conduction current
and regular endpoint displacement give vanishing pairings for these tests. -/
theorem no_diffuse_exact_pulse {T sheet : ℝ} (hT : 0 < T) (hsheet : 0 < sheet)
    {conduction displacement : ℕ → ℝ} (hc : Tendsto conduction atTop (𝓝 0))
    (he : Tendsto displacement atTop (𝓝 0)) :
    ¬ ∀ n, T * sheet ≤ conduction n + displacement n := by
  intro h
  have hzero : T * sheet ≤ 0 := by simpa using ge_of_tendsto' (hc.add he) h
  exact (mul_pos hT hsheet).not_ge hzero

/-- Pair a bounded shrinking test with ordinary bulk conduction and endpoint
displacement. An integrable envelope, for example the sum of the two absolute
densities, suffices even when the bulk density has no uniform pointwise bound. -/
theorem no_bulk_exact_pulse {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {T sheet : ℝ} (hT : 0 < T) (hsheet : 0 < sheet)
    (pairing : ℕ → X → ℝ) (bound : X → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (pairing n) ν) (hL : Integrable bound ν)
    (hbound : ∀ n, ∀ᵐ x ∂ν, ‖pairing n x‖ ≤ bound x)
    (hshrink : ∀ᵐ x ∂ν, Tendsto (fun n => pairing n x) atTop (𝓝 0)) :
    ¬ ∀ n, T * sheet ≤ ∫ x, pairing n x ∂ν := by
  intro h
  have hlim := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) bound
    hmeas hL hbound hshrink
  rw [integral_zero] at hlim
  exact (mul_pos hT hsheet).not_ge (ge_of_tendsto' hlim h)

end PlasmaLean.SheetCurrent
