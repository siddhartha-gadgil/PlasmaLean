/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BufferEnergyDefect
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Finite-window return bounds for cold electrons at a specular wall -/

public section
namespace PlasmaLean.Design.WallReturnAveraging

open MeasureTheory Set

/-- The integral in a window of noninteger length in periods is
sandwiched by the two adjacent integer multiples of the period mass.
The waveform may be merely integrable and nonnegative. -/
theorem periodic_window {f : ℝ → ℝ} {τ L : ℝ} {n : ℕ} (period : Function.Periodic f τ)
    (positive : 0 < τ) (nn : ∀ x, 0 ≤ f x)
    (localInt : ∀ a b, IntervalIntegrable f volume a b)
    (lower : (n : ℝ) * τ ≤ L) (upper : L ≤ ((n : ℝ) + 1) * τ) (a : ℝ) :
    (n : ℝ) * (∫ x in 0..τ, f x) ≤ (∫ x in a..a + L, f x) ∧
    (∫ x in a..a + L, f x) ≤ ((n : ℝ) + 1) * (∫ x in 0..τ, f x) := by
  have block (k : ℕ) :
      (∫ x in a..a + (k : ℝ) * τ, f x) = (k : ℝ) * (∫ x in 0..τ, f x) := by
    have h := period.intervalIntegral_add_zsmul_eq (k : ℤ) a localInt
    have base := period.intervalIntegral_add_eq a 0
    simp only [zero_add] at base
    simpa only [zsmul_eq_mul, Int.cast_natCast, base] using h
  have num : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) positive.le
  constructor
  · rw [← block]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall nn) (localInt ..)
  · have ext := block (n + 1)
    push_cast at ext
    rw [← ext]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall nn) (localInt ..)

/-- Over windows of length L, any period at most τmax admits at most
the fraction τmax/(L−τmax) of excess from the last partial return. -/
theorem count_ratio {period largest length count : ℝ}
    (size : period ≤ largest) (window : largest < length) (nonneg : 0 ≤ count)
    (rounding : length ≤ (count + 1) * period) :
    count + 1 ≤ length / (length - largest) * count := by
  have bound := mul_le_mul_of_nonneg_left size (show 0 ≤ count + 1 by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith only [bound, rounding]

/-- Cohorts may have unrelated periods and nonnegative amplitudes.
Their window and gain comparison integrates against any momentum weight
included in the measure. -/
theorem integrated_cohorts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {early late gained : X → ℝ} {R : ℝ}
    (e : Integrable early μ) (l : Integrable late μ) (g : Integrable gained μ)
    (cohort : ∀ᵐ p ∂μ, late p ≤ R * early p + gained p) :
    (∫ p, late p ∂μ) ≤ R * (∫ p, early p ∂μ) + ∫ p, gained p ∂μ := by
  have h := integral_mono_ae l ((e.const_mul R).add g) cohort
  change (∫ p, late p ∂μ) ≤ ∫ p, R * early p + gained p ∂μ at h
  rwa [integral_add (e.const_mul R) g, integral_const_mul] at h

/-- A two-sided recurrence comparison permits arbitrary declared cumulative
hazards and positive regenerated populations. The two returns may have
different multiplicities for each phase. -/
theorem surviving_window {early late gain inherited survival ratio : ℝ}
    (charge : late = inherited + gain)
    (lower : survival * early / ratio ≤ inherited) (upper : inherited ≤ ratio * early) :
    survival * early / ratio + gain ≤ late ∧ late ≤ ratio * early + gain := by
  constructor <;> linarith

/-- Combining the observed rise in the material pressure and its constant
energy with a nonincreasing high-energy complement prices the cold gain. -/
theorem cold_gain_required {early late highEarly highLate u pe pl made : ℝ}
    (initial : pe ≤ 480665 / 2) (terminal : 640000 / 2 ≤ pl)
    (stock : 149.8 * (3e22 * 1.602176634e-19) ≤ u)
    (earlyMoment : early + highEarly = 3 * pe - u)
    (lateMoment : late + highLate = 3 * pl - u)
    (tailPositive : 0 ≤ highEarly) (tailDrops : highLate ≤ highEarly)
    (returns : late ≤ 1.000004 * early + made) :
    239002 < made ∧ 0.995 * late < made := by
  constructor <;> linarith

/-- The finite operating windows tolerate additive errors in the
mean early and late cold observables. -/
theorem error_margin {early late made : ℝ} (earlyUpper : early ≤ 980)
    (rise : 239002.5 ≤ late - early)
    (returns : late - 1000 ≤ 1.000004 * (early + 1000) + made) :
    237002 < made := by linarith

/-- For arbitrary angular and energy distributions, the portion of the
inverse-Lorentz-factor energy above γ=4 is at most a quarter of the stock. -/
theorem unrestricted_gain {early late highEarly highLate ue ul pe pl made invCut ratio : ℝ}
    (pos : 0 ≤ ratio) (room : ratio ≤ 1 + invCut)
    (earlyMoment : early + highEarly = 3 * pe - ue)
    (lateMoment : late + highLate = 3 * pl - ul)
    (tailPositive : 0 ≤ highEarly) (tailBound : highLate ≤ invCut * ul)
    (energy : ue ≤ 3 * pe) (returns : late ≤ ratio * early + made) :
    3 * (pl - (1 + invCut) * pe) - (1 + invCut) * (ul - ue) ≤ made := by
  have bound := mul_le_mul_of_nonneg_left (show early ≤ 3 * pe - ue by linarith) pos
  have priced := mul_le_mul_of_nonneg_left energy (sub_nonneg.mpr room)
  linarith only [bound, priced, returns, lateMoment, tailBound]

/-- Planar physical cutoffs using the rest mass in kg, the elementary
charge in C, and the guide strength in tesla. -/
theorem planar_scales :
    2 * (3.141593 : ℝ) * 1.0062 * 9.10939e-31 / (1.60217e-19 * 4.9) < 7.34e-12 ∧
    (2 : ℝ) * 3.141593 * 4 * 9.10939e-31 / (1.60217e-19 * 4.9) < 30e-12 ∧
    (2 : ℝ) * 9.10939e-31 * 299792458 * 0.112 / (1.60217e-19 * 4.9) < 78e-6 ∧
    (1.0062 : ℝ)^2 - 1 < 0.112^2 ∧
    4e-6 / (4e-6 - 7.34e-12) < (1.000002 : ℝ) ∧
    2e-6 / (2e-6 - 7.34e-12) < (1.000004 : ℝ) ∧
    2e-6 / (2e-6 - 30e-12) < (1.00002 : ℝ) := by norm_num

/-- The larger deuterium period and rigidity bound both electron and
deuterium flights through the indicated tube. -/
theorem deut_scales :
    (2 : ℝ) * 3.141593 * 11 * 3.344e-27 / (1.60217e-19 * 4.9) < 295e-9 ∧
    (2 : ℝ) * 11 * 3.344e-27 * 299792458 / (1.60217e-19 * 4.9) < 29 ∧
    (2 : ℝ) * 3.344e-27 * 299792458 * 3.873 / (1.60217e-19 * 4.9) < 10 ∧
    (4 : ℝ)^2 - 1 ≤ 3.873^2 ∧
    (4e-6 : ℝ) / (4e-6 - 295e-9) < 12 / 11 ∧
    (3 : ℝ) * (640000 - 12 / 11 * 480665) > 346900 ∧
    (3 : ℝ) * (640000 - 5 / 4 * 480665) > 117506 ∧
    (3 : ℝ) * (320000 - 1.01 * (480665 / 2)) > 231792 := by norm_num

/-- The clipped Gaussian upper envelope has sufficient margin for an
optical-depth test on the actual histories. -/
theorem envelope_price :
    (955137 : ℝ) * 1.008 * (1.5 + 1.13 * 0.82 * 3.22) < 4.32e6 := by norm_num

theorem required_optical_depth {A envelope gain : ℝ} (cost : 239000 ≤ gain)
    (positive : 0 ≤ envelope) (cap : envelope ≤ 4.32e6)
    (source : gain ≤ (1 - Real.exp (-A)) * envelope) : 0.055 < A := by
  by_contra! h
  have bound : 1 - Real.exp (-A) ≤ 0.055 := by linarith [Real.add_one_le_exp (-A)]
  linarith only [source, cost, mul_le_mul_of_nonneg_right bound positive, cap]

end PlasmaLean.Design.WallReturnAveraging
