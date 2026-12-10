/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A helical trial displacement in a current-sheet equilibrium

For equal axial guide fields, the incompressible translation trial in a straight cylinder
has normalized energy at most `x² + c (1-x)² - 1`, where
`x = -A k a² / K` is the signed axial wave number and `c = (b²+a²)/(b²-a²)`
is the zero-wave-number vacuum compliance divided by the interface radius.
The energy-principle reduction and the variational upper bound on compliance are inputs.
The theorems identify the entire negative interval of the upper bound and show when
periodic axial harmonics necessarily hit it. The coefficients describe the straight
cylinder. Transferring the negative trial to a deformed wall needs a separate estimate.
-/

public section
namespace PlasmaLean.Stability.ConductingWallKink

/-- Upper bound on the normalized trial energy. The unit of energy is positive for
nonzero sheet circulation. -/
def trialBound (c x : ℝ) : ℝ := x ^ 2 + c * (1 - x) ^ 2 - 1

/-- A primitive factorization also identifies the neutral endpoints. -/
theorem trialBound_factor (c x : ℝ) :
    trialBound c x = (x - 1) * ((1 + c) * x - (c - 1)) := by
  unfold trialBound
  ring

theorem trialBound_neg_iff {c x : ℝ} (hc : 1 < c) :
    trialBound c x < 0 ↔ (c - 1) / (1 + c) < x ∧ x < 1 := by
  have hd : 0 < 1 + c := by linarith
  rw [trialBound_factor, mul_neg_iff, div_lt_iff₀ hd]
  constructor
  · rintro (⟨hx, hf⟩ | ⟨hx, hf⟩)
    · have h := mul_pos hd hx
      nlinarith
    · constructor <;> linarith [mul_comm x (1 + c)]
  · rintro ⟨hl, hu⟩
    exact Or.inr ⟨by linarith, by linarith [mul_comm x (1 + c)]⟩

/-- The cutoff for an interface at radius `a` inside a conducting wall at radius `b`
is its squared radius fraction. Here `r = (a/b)²`. -/
theorem radius_fraction {r : ℝ} (hr : r < 1) :
    (((1 + r) / (1 - r)) - 1) / (1 + (1 + r) / (1 - r)) = r := by
  have hd : 0 < 1 - r := by linarith
  have he : 1 + (1 + r) / (1 - r) ≠ 0 := by
    intro h
    have hm := congrArg (· * (1 - r)) h
    field_simp [hd.ne'] at hm
    linarith
  field_simp [hd.ne', he]
  ring

/-- If the physical inverse spacing `d = N |K| / (|A| a²)` is large enough, there
is an integer axial harmonic strictly inside the dangerous interval. -/
theorem exists_periodic_trial {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hwidth : 1 < d * (1 - r)) :
    ∃ n : ℤ, 0 < n ∧ r < (n : ℝ) / d ∧ (n : ℝ) / d < 1 := by
  refine ⟨⌊r * d⌋ + 1, ?_, ?_, ?_⟩
  · have hf : 0 ≤ ⌊r * d⌋ := Int.floor_nonneg.mpr (mul_pos hr hd).le
    omega
  · rw [lt_div_iff₀ hd]
    simp
  · rw [div_lt_iff₀ hd]
    push_cast
    nlinarith [Int.floor_le (r * d)]

/-- Any normalized energy with the stated trial bound is negative on the band. -/
theorem energy_neg_of_bound {c x energy : ℝ} (hc : 1 < c)
    (hl : (c - 1) / (1 + c) < x) (hu : x < 1)
    (he : energy ≤ trialBound c x) : energy < 0 :=
  he.trans_lt ((trialBound_neg_iff hc).mpr ⟨hl, hu⟩)

/-- At interface radius 3/4 and wall radius 1 the selected trial has a strict
margin. Any smaller absolute perturbation of its normalized energy preserves the sign. -/
theorem shaped_wall_margin {energy error : ℝ}
    (he : energy ≤ trialBound (25 / 7) (25 / 32) + error)
    (herr : error < 7 / 32) : energy < 0 := by
  norm_num [trialBound] at he
  linarith

/-- In the close-wall family the pressure difference is set at construction by
`8 μ₀ Δp = (K/a)²`. The harmonic meridional period fixes the signed sheet current
through `μ₀ I = 2πK`. Eliminating the field amplitude gives an operating constraint,
including on the shaped continuation when these same data are held fixed. -/
theorem close_wall_pressure_current {a μ K I Δp : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hpressure : 8 * μ * Δp = (K / a) ^ 2)
    (hcurrent : μ * I = 2 * Real.pi * K) :
    32 * Real.pi ^ 2 * a ^ 2 * Δp = μ * I ^ 2 := by
  field_simp [ha.ne'] at hpressure
  have hs := congrArg (fun x : ℝ => x ^ 2) hcurrent
  apply mul_left_cancel₀ hμ.ne'
  linear_combination 4 * Real.pi ^ 2 * hpressure - hs

/-- A lower bound on the required pressure rise and an upper bound on the magnitude
of the toroidal current can exclude this equilibrium family before kinetic modeling. -/
theorem close_wall_operating_exclusion {a μ I Δp pMin iMax : ℝ} (hμ : 0 < μ)
    (hpressure : pMin ≤ Δp) (hcurrent : |I| ≤ iMax)
    (hbudget : μ * iMax ^ 2 < 32 * Real.pi ^ 2 * a ^ 2 * pMin) :
    32 * Real.pi ^ 2 * a ^ 2 * Δp ≠ μ * I ^ 2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg I) hcurrent 2
  rw [sq_abs] at hi
  have hp := mul_le_mul_of_nonneg_left hpressure
    (show 0 ≤ 32 * Real.pi ^ 2 * a ^ 2 by positivity)
  linarith only [hp, hbudget, mul_le_mul_of_nonneg_left hi hμ.le]

/-- In a smooth radial MHD core the rigid helical translation cancels the guide-field
derivative and the bulk current terms. Here tOverR is the azimuthal field divided by
radius, and dt and dz are the radial derivatives of azimuthal and axial field. -/
theorem distributed_bulk_cancellation (k z tOverR dt dz : ℝ) :
    (k * z + tOverR) ^ 2 + (k * z + dt) ^ 2 + dz ^ 2 - dz ^ 2 -
        (dt + tOverR) * (2 * k * z + dt + tOverR) =
      2 * k ^ 2 * z ^ 2 - 2 * dt * tOverR := by
  ring

/-- Transparent-wall upper stiffness for the rigid helical translation.
The guide square is the cross-section mean of the squared internal axial field.
The edge variables give the exterior guide and azimuthal field at the plasma radius. -/
@[expose] noncomputable def transparentTrial
    (a guideSquare exteriorGuide edgeAzimuthal k : ℝ) : ℝ :=
  a * guideSquare * k ^ 2 + a * (exteriorGuide * k + edgeAzimuthal / a) ^ 2 -
    edgeAzimuthal ^ 2 / a

theorem transparentTrial_factor {a : ℝ} (ha : a ≠ 0) (zSq z t k : ℝ) :
    transparentTrial a zSq z t k = k * (a * (zSq + z ^ 2) * k + 2 * z * t) := by
  unfold transparentTrial
  field_simp [ha]
  ring

/-- Any nonzero edge current with a nonzero axial exterior guide has a negative
trial at some axial wave number under the supplied transparent-vacuum bound.
Arbitrary internal radial guide profiles enter through their one nonnegative moment. -/
theorem distributed_transparent_kink {a zSq z t : ℝ} (ha : 0 < a) (hzSq : 0 ≤ zSq)
    (hz : z ≠ 0) (ht : t ≠ 0) :
    transparentTrial a zSq z t (-(z * t) / (a * (zSq + z ^ 2))) < 0 := by
  have hsum : 0 < zSq + z ^ 2 := add_pos_of_nonneg_of_pos hzSq (sq_pos_of_ne_zero hz)
  have hd := mul_pos ha hsum
  rw [transparentTrial_factor ha.ne']
  have hid : a * (zSq + z ^ 2) * (-(z * t) / (a * (zSq + z ^ 2))) = -(z * t) := by
    field_simp [hd.ne']
  rw [hid]
  have heq : -(z * t) / (a * (zSq + z ^ 2)) * (-(z * t) + 2 * z * t) =
      -(z * t) ^ 2 / (a * (zSq + z ^ 2)) := by ring
  rw [heq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero hz ht))) hd

end PlasmaLean.Stability.ConductingWallKink
