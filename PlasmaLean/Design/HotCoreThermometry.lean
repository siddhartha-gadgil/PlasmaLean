/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HotPressureControl
public import PlasmaLean.Design.HotElectronAccommodation
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Thermometry and material incidence for the pressure-controlled hot gas -/

public section
namespace PlasmaLean.Design.HotCoreThermometry

open MeasureTheory Set

/-- The total number grows quadratically in the reciprocal fuel perturbation. -/
theorem count_excess {a : ℝ} (ha : 0 < a) :
    a + a⁻¹ - 2 = (a - 1) ^ 2 / a ∧ 2 ≤ a + a⁻¹ := by
  have h : a + a⁻¹ - 2 = (a - 1) ^ 2 / a := by field_simp; ring
  exact ⟨h, by linarith only [h, div_nonneg (sq_nonneg (a - 1)) ha.le]⟩

/-- Moving scalar pressure from unaccepted D packets to electrons keeps both
the prescribed raw pressure and the initial matched pressure at 60 keV. -/
theorem launch_allocation {S θ d : ℝ} (target : S * θ = 30) (headroom : d = 15 - θ) :
    (15 * S - 420 * (S - 2)) + S * (15 + 26 * d) = 60 ∧
      2 * S * θ = 60 := by
  rw [headroom]
  constructor
  · linear_combination -26 * target
  · linear_combination 2 * target

/-- The common thermal target heats when the released energy plus the thermal
count correction is positive. The common BGK rate cancels from this ledger. -/
theorem matched_heating {capacity slope eventRate A g : ℝ} (heat : 0 < capacity)
    (events : 0 < eventRate) (production : 0 < A + g)
    (ledger : capacity * slope = (A + g) * eventRate) : 0 < slope := by
  exact (mul_pos_iff_of_pos_left heat).mp (ledger ▸ mul_pos production events)

/-- Twenty-seven times the least remaining launch weight exceeds one over
the entire 1.5 s pulse when the fitted BGK rate is at most 1.5 per second. -/
theorem retained_margin {dose : ℝ} (cap : dose ≤ 9 / 4) : 1 < 27 * Real.exp (-dose) := by
  have h1 : Real.exp dose < Real.exp (3 * 1) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp (3 * 1) < 27 := by
    rw [show (3 * 1 : ℝ) = (1 + 1) + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith only [Real.exp_one_lt_three, Real.exp_pos 1,
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : (3 : ℕ) ≠ 0)]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (one_lt_div (Real.exp_pos dose)).mpr (h1.trans h2)

/-- The electron comparison works even where the common thermal target starts
below 15 keV. The finite remaining weight of the prepared electrons is counted. -/
theorem electron_floor {Te θ deficit dose : ℝ} (definition : deficit = 15 - θ)
    (nonneg : 0 ≤ deficit) (cap : dose ≤ 9 / 4)
    (mild : θ + Real.exp (-dose) * (15 + 26 * deficit - θ) ≤ Te) :
    15 ≤ Te := by
  have h := mul_le_mul_of_nonneg_right (retained_margin cap).le nonneg
  have eq : 15 + 26 * deficit - θ = 27 * deficit := by linarith
  rw [eq] at mild
  linarith only [mild, definition, h]

/-- The supporting-line estimate applies to every isotropic momentum law at
the N-285 electron density and pressure-temperature floors. Energies are in keV. -/
theorem hot_electron_incidence {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s y : X → ℝ) {M n : ℝ}
    (hm : 0 ≤ M) (mass : M ≤ 512) (density : 1e20 ≤ n)
    (hs : Integrable s μ) (hi : Integrable (fun x => s x * y x) μ)
    (shell : ∀ᵐ x ∂μ, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2)
    (pressure : 45 ≤ ∫ x, s x ∂μ) :
    8e12 < n * (1.602176634 / 10 ^ 16) * 299792458 / 4 * ∫ x, s x * y x ∂μ := by
  have h := HotElectronAccommodation.radial_moment μ s y hm (z := 0.148)
    (by norm_num) (by norm_num) hs hi shell
  have power : 8e12 < 1e20 * (1.602176634 / 10 ^ 16) * 299792458 / 4 *
      ∫ x, s x * y x ∂μ := by linarith only [h, mass, pressure]
  have positive : 0 ≤ ∫ x, s x * y x ∂μ := by linarith only [power]
  exact power.trans_le (by gcongr)

/-- At the measured mean cap even intermittent, partial material exposure to
the hot isotropic trace has a bounded area-time fraction. -/
theorem exposed_fraction {fraction gross : ℝ} (floor : 8e12 * fraction ≤ gross)
    (cap : gross ≤ 600) : fraction ≤ 7.5e-11 := by linarith

/-- On the round torus the normal density is at least two over pi times
uniform spherical area. Integrating the positive cosine after a 0.01 normal
error and a one-percent area error still gives a direction-independent floor. -/
theorem perturbed_normal_average : (0.1544 : ℝ) < 0.99 * (2 / Real.pi) * (1 - 0.01)^2 / 4 := by
  field_simp
  linarith only [Real.pi_lt_d4]

/-- In meridional averaging the horizontal viewing direction minimizes the
amplitude of the normal cosine at every toroidal angle. -/
theorem meridional_amplitude {u v k : ℝ} (unit : u ^ 2 + v ^ 2 = 1) (cosine : k ^ 2 ≤ 1) :
    k ^ 2 ≤ (u * k) ^ 2 + v ^ 2 := by
  nlinarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr cosine),
    congrArg (fun a : ℝ => a * k ^ 2) unit]

/-- The exact worst direction of the round torus improves the lower
estimate on the perturbed torus. Only its outward hemisphere pays the error. -/
theorem paired_normal_average : (0.19566 : ℝ) < 0.99 * (2 / Real.pi ^ 2 - 0.005) := by
  field_simp
  nlinarith only [mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d4]

/-- Whole-wall power of an arbitrary common angular spectrum. The deficit
counts the missing incident energy when actual traces fall below it. -/
theorem common_angular_trace {fullPower gross missing : ℝ} (hot : 4 * 8e12 < fullPower)
    (coverage : 0.19566 * fullPower ≤ gross + missing) :
    6.26112e12 < gross + missing := by linarith

/-- Spherical averaging chooses a single detector direction after integration
over the fixed gate, allowing its local angular spectrum to vary in time. -/
theorem detector_direction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (dose : X → ℝ) {bound : ℝ}
    (hi : Integrable dose μ) (mean : bound < ∫ n, dose n ∂μ) :
    ∃ n, bound < dose n := by
  by_contra! h
  have H := integral_mono hi (integrable_const bound) h
  have H' : (∫ n, dose n ∂μ) ≤ bound := by simpa using H
  exact (not_le_of_gt mean) H'

/-- The normalized gate-area measure can be non-atomic, with a different
electron law at every exposed point. The measured gross cap bounds the
measure of the hot part of the actual trace. -/
theorem material_exposure {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    (μ : Measure W) [IsProbabilityMeasure μ] {A : Set W} (meas : MeasurableSet A)
    (law : W → Measure X) (prob : ∀ w, IsProbabilityMeasure (law w))
    (s y : X → ℝ) {M : ℝ} (hm : 0 ≤ M) (mass : M ≤ 512) (n gross : W → ℝ)
    (hg : Integrable gross μ) (positive : ∀ᵐ w ∂μ, 0 ≤ gross w)
    (hot : ∀ᵐ w ∂μ, w ∈ A → 1e20 ≤ n w ∧ Integrable s (law w) ∧
      Integrable (fun x => s x * y x) (law w) ∧
      (∀ᵐ x ∂law w, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2) ∧
      45 ≤ (∫ x, s x ∂law w) ∧
      n w * (1.602176634 / 10 ^ 16) * 299792458 / 4 *
        (∫ x, s x * y x ∂law w) ≤ gross w)
    (cap : (∫ w, gross w ∂μ) ≤ 600) : μ.real A ≤ 7.5e-11 := by
  have lower : ∀ᵐ w ∂μ, A.indicator (fun _ => (8e12 : ℝ)) w ≤ gross w := by
    filter_upwards [hot, positive] with w hw hp
    by_cases hA : w ∈ A
    · obtain ⟨hn, hs, hi, shell, pressure, trace⟩ := hw hA
      let _ := prob w
      simpa [Set.indicator_of_mem hA] using
        (hot_electron_incidence (law w) s y hm mass hn hs hi shell pressure).le.trans trace
    · simpa [Set.indicator_of_notMem hA] using hp
  have h := integral_mono_ae ((integrable_const (8e12 : ℝ)).indicator meas) hg lower
  rw [integral_indicator meas, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact exposed_fraction h cap

/-- Integrate the geometry over a common nonnegative momentum spectrum,
with the material and the momentum variables on different measure spaces.
The energy weight may already contain the finite-time occupation measure. -/
theorem angular_area_integral {W P : Type*} [MeasurableSpace W] [MeasurableSpace P]
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure P) [SFinite ν]
    (incident : W → P → ℝ) (energy : P → ℝ)
    (hi : Integrable (Function.uncurry incident) (μ.prod ν)) (he : Integrable energy ν)
    (geometry : ∀ᵐ p ∂ν, 0.19566 * energy p ≤ ∫ w, incident w p ∂μ)
    (hot : 4 * 8e12 < ∫ p, energy p ∂ν) {gross missing : ℝ}
    (trace : (∫ w, ∫ p, incident w p ∂ν ∂μ) ≤ gross + missing) :
    6.26112e12 < gross + missing := by
  have h := integral_mono_ae (he.const_mul 0.19566) hi.integral_prod_right geometry
  simp only [Function.uncurry_apply_pair] at h
  rw [integral_const_mul, ← integral_integral_swap hi] at h
  exact common_angular_trace hot (h.trans trace)

end PlasmaLean.Design.HotCoreThermometry
