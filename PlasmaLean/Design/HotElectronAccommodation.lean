/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Electron wall accommodation at the four-percent burn gate

For isotropic electrons, radial number-law averages give one-way kinetic power
as `n ⟨K v⟩ / 4`. On the relativistic mass shell set `y = K / (c |p|)`
(with value zero at rest), `s = p·v` and rest energy `M` in keV. Then
`K v / c = s y`. A supporting line gives a sharp moment inequality. The
remaining lemmas use actual whole-history boundary and source ledgers. -/

public section

namespace PlasmaLean.Design.HotElectronAccommodation

open MeasureTheory

/-- A supporting line to the radial relation between `p·v` and `K v/c`.
Equality holds on the shell `y = z` and the inequality includes the zero-momentum atom. -/
theorem mass_shell_support {M y z s : ℝ} (hM : 0 ≤ M) (hy : 0 ≤ y) (hy1 : y < 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (shell : s * (1 - y ^ 4) = 4 * M * y ^ 2) :
    z * (3 + z ^ 4) * s - 4 * M * z ^ 3 ≤ 2 * (1 + z ^ 4) * (s * y) := by
  have gap : 0 < 1 - y ^ 4 := sub_pos.mpr (pow_lt_one₀ hy hy1 (by norm_num))
  have yz : y ^ 2 * z ^ 3 ≤ y := by
    calc
      _ ≤ y ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hz hz1) (sq_nonneg y)
      _ ≤ y := by nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy1.le)]
  apply le_of_mul_le_mul_right (a := 1 - y ^ 4) _ gap
  have remn : 0 ≤ 4 * M * (y - z) ^ 2 * (2 * y + z - y ^ 2 * z ^ 3) :=
    mul_nonneg (by positivity) (by linarith only [yz, hy, hz])
  calc
    _ ≤ (z * (3 + z ^ 4) * s - 4 * M * z ^ 3) * (1 - y ^ 4) +
        4 * M * (y - z) ^ 2 * (2 * y + z - y ^ 2 * z ^ 3) := le_add_of_nonneg_right remn
    _ = 2 * (1 + z ^ 4) * (s * y) * (1 - y ^ 4) := by
      linear_combination (z * (3 + z ^ 4) - 2 * (1 + z ^ 4) * y) * shell

/-- The supporting line integrates against any radial probability, including a cold atom. -/
theorem radial_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s y : X → ℝ) {M z : ℝ} (hM : 0 ≤ M) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : Integrable s μ) (hi : Integrable (fun x => s x * y x) μ)
    (shell : ∀ᵐ x ∂μ, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2) :
    z * (3 + z ^ 4) * (∫ x, s x ∂μ) - 4 * M * z ^ 3 ≤
      2 * (1 + z ^ 4) * ∫ x, s x * y x ∂μ := by
  have h := integral_mono_ae ((hs.const_mul (z * (3 + z ^ 4))).sub
    (integrable_const (4 * M * z ^ 3))) (hi.const_mul (2 * (1 + z ^ 4))) (by
    filter_upwards [shell] with x hx
    exact mass_shell_support hM hx.1 hx.2.1 hz hz1 hx.2.2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hs.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    integral_const_mul] at h
  simpa [Measure.real] using h

/-- One-way SI power for the N-261 minimum pressure temperature and density.
The electron radial law may vary throughout the pulse. -/
theorem nominal_incidence {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (s y : X → ℝ) {M : ℝ} (hM : 0 ≤ M) (hM1 : M ≤ 512)
    (hs : Integrable s μ) (hi : Integrable (fun x => s x * y x) μ)
    (shell : ∀ᵐ x ∂μ, 0 ≤ y x ∧ y x < 1 ∧ s x * (1 - y x ^ 4) = 4 * M * y x ^ 2)
    (pressure : 3 * 11.86 ≤ ∫ x, s x ∂μ) :
    5.62 * 10 ^ 12 < 10 ^ 20 * (1.602176634 / 10 ^ 16) * 299792458 / 4 *
      ∫ x, s x * y x ∂μ := by
  have h := radial_moment μ s y hM (z := 0.13) (by norm_num) (by norm_num) hs hi shell
  linarith only [h, hM1, pressure]

/-- The maximum microscopic burn rate supplies an actual minimum exposure time. -/
theorem gate_clock {T : ℝ} (b db : ℝ → ℝ) (hT : 0 < T) (initial : b 0 = 0)
    (gate : b T = 0.04) (cont : ContinuousOn b (Set.Icc 0 T))
    (der : ∀ t ∈ Set.Ioo 0 T, HasDerivAt b (db t) t) (cap : ∀ t ∈ Set.Ioo 0 T, db t ≤ 0.09) :
    0.44 < T := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope b db hT cont der
  rw [initial, gate, sub_zero, sub_zero] at eq
  have h := (div_le_iff₀ hT).mp (eq ▸ cap x hx)
  linarith only [h]

/-- The area-time integral gives an incident-energy floor for the participating trace. -/
theorem trace_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (q : X → ℝ) {lower : ℝ} (hq : Integrable q μ) (dom : ∀ᵐ x ∂μ, lower ≤ q x) :
    μ.real Set.univ * lower ≤ ∫ x, q x ∂μ := by
  have h := integral_mono_ae (integrable_const lower) hq dom
  simpa [integral_const, smul_eq_mul] using h

/-- Sharp whole-history product bound from integrated gross participation, net removal,
area, elapsed time and energy conservation. All available energy is per vessel volume. -/
theorem product_bound {participation accommodation incident discharged budget : ℝ}
    {a areaRatio duration power geometry : ℝ} (hf : 0 ≤ participation) (hr : 0 ≤ accommodation)
    (ha : 0 < a) (hT : 0 < duration) (hQ : 0 < power) (hg : 0 < geometry)
    (area : geometry ≤ a * areaRatio)
    (trace : participation * (areaRatio * duration * power) ≤ incident)
    (response : accommodation * incident ≤ discharged) (ledger : discharged ≤ budget) :
    participation * accommodation ≤ budget * a / (geometry * duration * power) := by
  apply (le_div_iff₀ (by positivity : 0 < geometry * duration * power)).mpr
  calc
    _ ≤ participation * accommodation * (a * areaRatio * duration * power) := by gcongr
    _ = accommodation * (participation * (areaRatio * duration * power)) * a := by ring
    _ ≤ budget * a := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left trace hr).trans (response.trans ledger)) ha.le

/-- The radius bound and fixed microscopic minimum clock give a per-metre tolerance.
`budget` is keV per initially loaded pair, with at most 5×10¹⁹ pairs per cubic metre. -/
theorem nominal_tolerance {f r a ell budget : ℝ} (hB : 0 < budget) (he : 0 < ell)
    (size : a ≤ 2.1536 * ell)
    (necessary : f * r ≤ (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * budget) * a /
      ((2 - 3 / 10 ^ 9) * 0.44 * (5.62 * 10 ^ 12))) :
    f * r < 0.000000003489 * budget * ell := by
  calc
    _ ≤ _ := necessary
    _ ≤ (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * budget) * (2.1536 * ell) /
        ((2 - 3 / 10 ^ 9) * 0.44 * (5.62 * 10 ^ 12)) := by gcongr
    _ = (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * 2.1536 /
        ((2 - 3 / 10 ^ 9) * 0.44 * (5.62 * 10 ^ 12))) * (budget * ell) := by ring
    _ < _ := by
      have hc : (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * 2.1536 /
          ((2 - 3 / 10 ^ 9) * 0.44 * (5.62 * 10 ^ 12)) : ℝ) < 0.000000003489 := by norm_num
      simpa only [mul_assoc] using mul_lt_mul_of_pos_right hc (mul_pos hB he)

/-- Concrete all-product and charged-only tolerances in terms of major and minor scales. -/
theorem scale_examples {R ell product : ℝ} (he : 0 < ell) (size : 1013916310 * ell ≤ R) :
    (product < 0.000000003489 * 830 * ell →
      product < 2.86 / 10 ^ 15 * R ∧ (ell ≤ 4 → product < 1.16 / 10 ^ 5)) ∧
    (product < 0.000000003489 * 258.4 * ell →
      product < 8.90 / 10 ^ 16 * R ∧ (ell ≤ 4 → product < 3.61 / 10 ^ 6)) := by
  constructor <;> intro h <;> constructor
  · linarith only [h, size, he]
  · intro e
    linarith only [h, e]
  · linarith only [h, size, he]
  · intro e
    linarith only [h, e]

/-- Bounded electron speed in a selected energy bin and the cosine-weighted
30-degree incidence cone yield a gross material-test power above 1.2 GW/m². -/
theorem band_power {numberFraction speed : ℝ} (hf : 0.0016 ≤ numberFraction)
    (hv : 63000000 ≤ speed) :
    1.2 * 10 ^ 9 < 10 ^ 20 * (1.602176634 / 10 ^ 16) * 12 * speed * numberFraction / 16 := by
  have h := mul_le_mul hf hv (by norm_num : (0 : ℝ) ≤ 63000000) (by linarith : 0 ≤ numberFraction)
  linarith only [h]

/-- The restricted-band all-product budget alone has a measurable four-metre threshold. -/
theorem band_tolerance {a ell R product : ℝ} (he : 0 < ell)
    (size : a ≤ 2.1536 * ell) (count : 1013916310 * ell ≤ R)
    (necessary : product ≤ (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * 830) * a /
      ((2 - 3 / 10 ^ 9) * 0.44 * (1.2 * 10 ^ 9))) :
    product < 1.34 / 10 ^ 11 * R ∧ (ell ≤ 4 → product < 0.0543) := by
  let k : ℝ := (5 * 10 ^ 19 * (1.602176634 / 10 ^ 16) * 830) /
    ((2 - 3 / 10 ^ 9) * 0.44 * (1.2 * 10 ^ 9))
  have hk : 0 ≤ k := by norm_num [k]
  have hc : k * 2.1536 ≤ 0.01356 := by norm_num [k]
  have hw : product ≤ 0.01356 * ell := calc
    _ ≤ k * a := by simpa only [k, div_mul_eq_mul_div] using necessary
    _ ≤ k * (2.1536 * ell) := mul_le_mul_of_nonneg_left size hk
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc he.le
  constructor
  · linarith only [hw, count, he]
  · intro h
    linarith only [hw, h]

end PlasmaLean.Design.HotElectronAccommodation
