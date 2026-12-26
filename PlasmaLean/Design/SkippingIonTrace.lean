/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CanonicalBelt

/-! # Opposite tangential ion streams at a material trace

Speeds in the ion boxes are kinetic momenta divided by the rest mass, in
metres per second. Only the wall-connected momentum comparison is tested.
-/

public section
namespace PlasmaLean.Design.SkippingIonTrace

/-- The negative tangential stream turns before the section, while the
opposite stream's section normal momentum is at most 1.48 times its launch
value. Both bounds follow from the conserved transverse momentum radius. -/
theorem four_box_crossing {a b d : ℝ}
    (normal : 0 ≤ a)
    (skip : a ^ 2 < 2 * d * b)
    (reach : 2 * d * b ≤ (1.48 ^ 2 - 1) * a ^ 2) :
    a ^ 2 - 2 * d * b - d ^ 2 < 0 ∧
    Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) ≤ 1.48 * a := by
  constructor
  · nlinarith [sq_nonneg d]
  · apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_nonneg d]

/-- The support and guide interval give both hypotheses for deuterium. -/
theorem deuterium_box {a b d : ℝ} (amin : 13.9 ≤ a) (amax : a ≤ 14.1)
    (bmin : 260 ≤ b) (bmax : b ≤ 266) (dmin : 0.386 ≤ d) (dmax : d ≤ 0.421) :
    a ^ 2 < 2 * d * b ∧ 2 * d * b ≤ (1.48 ^ 2 - 1) * a ^ 2 := by
  have lo : (0.386 : ℝ) * 260 ≤ d * b := by gcongr
  have hi : d * b ≤ 0.421 * 266 := by gcongr
  have sa := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13.9) amin 2
  have sb := pow_le_pow_left₀ (by linarith : 0 ≤ a) amax 2
  constructor <;> linarith

/-- The same bounds hold for tritium with its lower normal momentum per mass. -/
theorem tritium_box {a b d : ℝ} (amin : 11.3 ≤ a) (amax : a ≤ 11.5)
    (bmin : 260 ≤ b) (bmax : b ≤ 266) (dmin : 0.258 ≤ d) (dmax : d ≤ 0.281) :
    a ^ 2 < 2 * d * b ∧ 2 * d * b ≤ (1.48 ^ 2 - 1) * a ^ 2 := by
  have lo : (0.258 : ℝ) * 260 ≤ d * b := by gcongr
  have hi : d * b ≤ 0.281 * 266 := by gcongr
  have sa := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11.3) amin 2
  have sb := pow_le_pow_left₀ (by linarith : 0 ≤ a) amax 2
  constructor <;> linarith

/-- Gross incident energy of both cold ion boxes in SI units. -/
theorem ion_power :
    2.2 * (10 : ℝ) ^ 22 / 4 *
      ((3.35 / 10 ^ 27) * 14.1 * (14.1 ^ 2 + 266 ^ 2 + 20 ^ 2) +
       (5.02 / 10 ^ 27) * 11.5 * (11.5 ^ 2 + 266 ^ 2 + 20 ^ 2)) < 42 := by
  norm_num

/-- At least this much normal stress is available when only one half can
reach the section, even when the wall uses the minimum cold fraction. -/
theorem ion_stress_saving :
    0.0072 < (0.999 - 1.48 / 2) * (2.2 * (10 : ℝ) ^ 22) / 1.001 *
      ((3.33 / 10 ^ 27) * 13.9 ^ 2 + (4.99 / 10 ^ 27) * 11.3 ^ 2) := by
  norm_num

/-- Transverse pressure of a narrow shell stays small on every visible
orbit if the canonical momentum shift is smaller than its launch radius. -/
theorem shell_stress_price {pressure flux : ℝ}
    (p : pressure ≤ 1400000)
    (bound : flux ≤ 3 * pressure * (1 / 10 ^ 14) * (1 / 10 ^ 14 + 2)) :
    flux < 1 / 10 ^ 6 := by linarith

/-- The electron smoothing allowance and all energetic pressure carriers
leave a strict material surplus on this interval of depths. -/
theorem section_surplus {electronDifference ionDifference fastDifference : ℝ}
    (electrons : electronDifference ≤ (0.1861 - 0.999 * 0.1498) * 0.145 + 0.0002)
    (ions : ionDifference ≤ -0.0072) (fast : fastDifference ≤ 0.000001) :
    electronDifference + ionDifference + fastDifference < -0.0015 := by linarith

end PlasmaLean.Design.SkippingIonTrace
