/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CanonicalHarmonic

/-! # A material density ceiling for a single canonical harmonic

Number and incident energy are ring averages normalized by their
constant-fill values. The second lower bound comes from applying the
maximum incidence cost to the vacant part of the allowed occupation.
-/

public section
namespace PlasmaLean.Design.HarmonicDensityCeiling

/-- Taylor polynomial of sinc through degree 28. -/
def sincPoly (x : ℚ) : ℚ :=
  ((List.range 15).map fun j => (-1 : ℚ) ^ j * x ^ (2 * j) / (2 * j + 1).factorial).sum

/-- Taylor polynomial through term 14 for the two cylindrical Bessel functions. -/
def besselPoly (order : ℕ) (x : ℚ) : ℚ :=
  ((List.range 15).map fun j => (-1 : ℚ) ^ j * (x / 2) ^ (2 * j + order) /
    (j.factorial * (j + order).factorial)).sum

/-- Exact samples of 3 sinc minus twice J₀, before adding the series error. -/
theorem sample_table : (List.range 41).all (fun i =>
    let x : ℚ := ((i + 24 : ℕ) : ℚ) / 8
    decide (|3 * sincPoly x - 2 * besselPoly 0 x| < 0.67)) := by decide +kernel

/-- First omitted series terms at the common upper endpoint. -/
theorem taylor_remainders :
    (8 : ℚ) ^ 30 / (31 : ℕ).factorial < 1 / 10 ^ 6 ∧
    (4 : ℚ) ^ 30 / (15 : ℕ).factorial ^ 2 < 1 / 10 ^ 6 ∧
    (4 : ℚ) ^ 31 / ((15 : ℕ).factorial * (16 : ℕ).factorial) < 1 / 10 ^ 6 := by
  decide +kernel

/-- Endpoint samples securing the decreasing Bessel energy on the infinite tail. -/
theorem endpoint_table :
    |besselPoly 0 8| < 0.172 ∧ |besselPoly 1 8| < 0.235 := by decide +kernel

/-- The continuum error between adjacent exact samples, including all
omitted Taylor terms, stays below the required kernel margin. -/
theorem between_samples {value polynomial : ℝ} (node : |polynomial| < 0.67)
    (error : |value - polynomial| ≤ (7 / 2) / 16 + 5 / 10 ^ 6) :
    |value| < 1 := by
  calc
    |value| = |(value - polynomial) + polynomial| := by ring_nf
    _ ≤ |value - polynomial| + |polynomial| := abs_add_le _ _
    _ < 1 := by linarith

/-- Beyond the tabulated interval a decreasing Bessel energy bounds J₀,
and sinc is at most the reciprocal argument. -/
theorem tail_kernel {s j : ℝ} (sinc : |s| ≤ 1 / 8)
    (energy : j ^ 2 ≤ 0.173 ^ 2 + 0.236 ^ 2) :
    |3 * s - 2 * j| < 1 := by
  have jbound : |j| < 0.3 := (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)
  calc
    |3 * s - 2 * j| ≤ |3 * s| + |2 * j| := abs_sub _ _
    _ < 1 := by rw [abs_mul, abs_mul]; norm_num; linarith

/-- On a pitch ring the sharp 2/3 estimate is linear in the amplitude.
Any phase is allowed and a convex combination preserves the inequality. -/
theorem ring_lower {a b J S : ℝ} (amplitude : |b| ≤ a)
    (kernel : |3 * S - 2 * J| ≤ 1) :
    (2 / 3) * (a + b * J) ≤ a + b * S := by
  have ab : |b * (3 * S - 2 * J)| ≤ a := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left kernel (abs_nonneg _)).trans (by simpa using amplitude)
  linarith [(abs_le.mp ab).1]

/-- Upper incidence of the unoccupied part at Pauli capacity one produces
the second, steeper affine price. -/
theorem vacant_price {u q K : ℝ} (vacant : 1 - q ≤ K * (1 - u)) :
    1 - K * (1 - u) ≤ q := by linarith

/-- At the crossing the two straight lower bounds join into a cumulative
cost with successive slopes k and K. -/
theorem stack_price {u q k K p : ℝ} (first : k * u ≤ q)
    (second : 1 - K * (1 - u) ≤ q) (meet : (K - k) * p = K - 1) :
    k * min u p + K * max (u - p) 0 ≤ q := by
  by_cases h : u ≤ p
  · simpa [min_eq_left h, max_eq_right (sub_nonpos.mpr h)] using first
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    linarith

/-- Two positive occupation capacities combine by Cauchy–Schwarz. -/
theorem combined_square {n₁ n₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (n₁ + n₂) ^ 2 ≤ (a + b) * (n₁ ^ 2 / a + n₂ ^ 2 / b) := by
  field_simp
  nlinarith [sq_nonneg (b * n₁ - a * n₂)]

/-- The enhancement of the relaxed number-squared capacity for the two slopes. -/
theorem stack_capacity {K : ℝ} (large : 1 < K) :
    let p := (K - 1) / (K - 2 / 3)
    p / (2 / 3) + (1 - p) / K = 3 / 2 - 1 / (2 * K) := by
  dsimp
  have kpos : K ≠ 0 := by linarith
  have kn : K - 2 / 3 ≠ 0 := by linarith
  field_simp [kpos, kn]
  ring_nf
  field_simp [show -2 + K * 3 ≠ 0 by linarith]
  ring

/-- Rounded constants in the material pressure and heat inequalities. -/
noncomputable def minimumHeat (pressure : ℝ) : ℝ :=
  0.97 * (8 / 9.87) * 592 / 1.182 * (0.9848 * pressure / (320435.3268 * 1.505)) ^ 2

theorem operating_numbers : 600 < minimumHeat 604500 ∧ 666 < minimumHeat 637000 := by
  norm_num [minimumHeat]

/-- Total measured pressure below this threshold follows for any state
with the common wall or space-time averaged readouts. -/
theorem measured_pressure {pressure heat : ℝ}
    (estimate : minimumHeat pressure ≤ heat) (cap : heat ≤ 600) : pressure < 604500 := by
  by_contra! large
  have cmp : minimumHeat 604500 ≤ minimumHeat pressure := by unfold minimumHeat; gcongr
  linarith [operating_numbers.1]

theorem late_heat {pressure heat : ℝ} (late : 637000 ≤ pressure)
    (estimate : minimumHeat pressure ≤ heat) : 666 < heat := by
  have cmp : minimumHeat 637000 ≤ minimumHeat pressure := by unfold minimumHeat; gcongr
  linarith [operating_numbers.2]

end PlasmaLean.Design.HarmonicDensityCeiling
