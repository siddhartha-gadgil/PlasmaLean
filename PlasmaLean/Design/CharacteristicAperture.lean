/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! # Two multipliers for charged specular characteristics in toroidal tubes

The radial support-vector multiplier controls the sum of the incidence
cosines. A meridional canonical angular momentum then controls radial
excursions of particles with bounded transverse rigidity through any
number of impacts. The core and wall are separated by a finite gyroradius.
-/

public section
noncomputable section
namespace PlasmaLean.Design.CharacteristicAperture
open MeasureTheory

/-- The transverse Lorentz terms cancel in the derivative of the corrected
radial coordinate. The errors are the actual field and bend remainders. -/
theorem canonical_derivative (x z u w p q d B errX errZ : ℝ)
    (px : p = d * u) (pz : q = d * w) :
    B * (x * u + z * w) -
      (u * q - w * p + x * (B * u + errZ) - z * (-B * w + errX)) =
      z * errX - x * errZ := by rw [px, pz]; ring

/-- A specular impulse changes the meridional determinant only through
the angular component of the material normal. -/
theorem canonical_kick (x z px pz nx nz impulse : ℝ) :
    x * (pz - impulse * nz) - z * (px - impulse * nx) - (x * pz - z * px) =
      -impulse * (x * nz - z * nx) := by ring

/-- Radial support-vector jumps bound total incidence on a regular history.
Each jump has a uniform positive lever arm; the number of hits is arbitrary. -/
theorem reflection_budget {ι : Type*} (hits : Finset ι) (inc lever : ι → ℝ)
    {lower duration bound flight initial final : ℝ} (hl : 0 < lower)
    (hi : ∀ i ∈ hits, 0 ≤ inc i) (ha : ∀ i ∈ hits, lower ≤ lever i)
    (balance : final - initial = flight - ∑ i ∈ hits, 2 * lever i * inc i)
    (integrated : flight ≤ duration) (start : initial ≤ bound) (finish : -bound ≤ final) :
    ∑ i ∈ hits, inc i ≤ (2 * bound + duration) / (2 * lower) := by
  have h := Finset.sum_le_sum (s := hits) (fun i h ↦
    mul_le_mul_of_nonneg_right (show 2 * lower ≤ 2 * lever i by linarith only [ha i h]) (hi i h))
  rw [← Finset.mul_sum] at h
  apply (le_div_iff₀ (by linarith : 0 < 2 * lower)).mpr
  linarith

/-- Accumulating canonical-coordinate jumps requires only a summed aperture
bound. Individual flight times and the number of impacts do not enter. -/
theorem excursion {ι : Type*} (hits : Finset ι) (inc kick : ι → ℝ)
    {I₀ I₁ flight rate exposure cap S : ℝ} (hc : 0 ≤ cap)
    (balance : I₁ - I₀ = flight + ∑ i ∈ hits, kick i)
    (continuous : |flight| ≤ rate * exposure)
    (jump : ∀ i ∈ hits, |kick i| ≤ cap * inc i)
    (budget : ∑ i ∈ hits, inc i ≤ S) : |I₁ - I₀| ≤ rate * exposure + cap * S := by
  have h := Finset.sum_le_sum jump
  rw [← Finset.mul_sum] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left budget hc)
  rw [balance]
  exact (abs_add_le ..).trans (add_le_add continuous ((Finset.abs_sum_le_sum_abs ..).trans hs))

/-- A small drift in pitch preserves a transverse rigidity bound. -/
theorem transverse_rigidity {p μ₀ μ₁ μmax Δ : ℝ}
    (pitch : |μ₀ - μ₁| ≤ Δ) (sumBound : |μ₀ + μ₁| ≤ 2)
    (start : p ^ 2 * (1 - μ₀ ^ 2) ≤ μmax) :
    p ^ 2 * (1 - μ₁ ^ 2) ≤ μmax + 2 * p ^ 2 * Δ := by
  have m := abs_mul (μ₀ - μ₁) (μ₀ + μ₁)
  have h := mul_le_mul pitch sumBound (abs_nonneg _) (show 0 ≤ Δ from (abs_nonneg _).trans pitch)
  have diff := (le_abs_self ((μ₀ - μ₁) * (μ₀ + μ₁))).trans (m.le.trans h)
  have q := mul_le_mul_of_nonneg_left diff (sq_nonneg p)
  linarith

/-- Grazing trajectories with infinitely many transverse hits in finite
time have zero initial phase measure if the integrated counting budget
is finite. This also applies in a wall-time chart with the flux measure. -/
theorem no_infinite_count {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (A : Set X) (C : ℝ)
    (count : ∀ N : ℕ, (N : ℝ) * μ.real A ≤ C) : μ A = 0 := by
  have h : μ.real A = 0 := by
    by_contra h
    have hp : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    obtain ⟨N, hn⟩ := exists_nat_gt (C / μ.real A)
    have hh := (div_lt_iff₀ hp).mp hn
    linarith only [hh, count N]
  exact (measureReal_eq_zero_iff (measure_ne_top μ A)).mp h

/-- Core and wall transverse uncertainties leave a strict radial reserve. -/
theorem millimetre_reserve :
    (2 * (1.001 * 0.026) + 0.002 : ℝ) < 0.055 := by norm_num

/-- Finite gyroradius at each endpoint and the canonical excursion
control radial position (all coordinates in squared minor-radius units). -/
theorem squared_radius {h₀ h₁ I₀ I₁ L e : ℝ}
    (a : |h₀ - I₀| ≤ L) (b : |h₁ - I₁| ≤ L) (c : |I₁ - I₀| ≤ e) :
    |h₁ - h₀| ≤ 2 * L + e := by
  rcases abs_le.mp a with ⟨a₁, a₂⟩
  rcases abs_le.mp b with ⟨b₁, b₂⟩
  rcases abs_le.mp c with ⟨c₁, c₂⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- One millimetre minor radius and the N350 rigidity reserve separate
the original 0.60 core from the wall for the whole finite flight. -/
theorem reservoir_origin {r₀ r₁ : ℝ} (pos : 0 ≤ r₀) (pos₁ : 0 ≤ r₁)
    (drift : |r₁ ^ 2 / 2 - r₀ ^ 2 / 2| ≤ 0.055) :
    (r₁ ≤ 0.60 → r₀ < 0.70) ∧ (0.999 ≤ r₁ → 0.88 < r₀) := by
  rcases abs_le.mp drift with ⟨lo, hi⟩
  constructor
  · intro hr
    by_contra! opposite
    have h₁ := pow_le_pow_left₀ pos₁ hr 2
    have h₀ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.70) opposite 2
    linarith
  · intro hr
    by_contra! opposite
    have h₀ := pow_le_pow_left₀ pos opposite 2
    have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.999) hr 2
    linarith

/-- Absolute control of a compactly supported distribution against a
moment weight controls each bulk or half-space wall reading. -/
theorem moment_error {X : Type*} [MeasurableSpace X] (μ : Measure X) (g f W : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hW : Integrable W μ)
    (diff : ∀ᵐ x ∂μ, |g x - f x| ≤ W x) :
    |(∫ x, g x ∂μ) - ∫ x, f x ∂μ| ≤ ∫ x, W x ∂μ := by
  rw [← integral_sub hg hf]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hg.sub hf).abs hW diff)

end PlasmaLean.Design.CharacteristicAperture
