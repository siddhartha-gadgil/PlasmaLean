/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReturningThermalFloor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Electrostatic returns on a conducting wall

The tangential kinetic energy at fixed normal depth supplies a common barrier.
Numerical inequalities below use physical SI units.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ElectrostaticEdgeBarrier

/-- The speed in one momentum direction increases strictly with its momentum magnitude. -/
theorem tangential_speed_mono {m x y : ℝ} (mass : 0 < m) (hx : 0 ≤ x) (xy : x < y) :
    x / Real.sqrt (m ^ 2 + x ^ 2) < y / Real.sqrt (m ^ 2 + y ^ 2) := by
  have ep : 0 < Real.sqrt (m ^ 2 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have fp : 0 < Real.sqrt (m ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_lt_div_iff₀ ep fp]
  have sx := Real.sq_sqrt (show 0 ≤ m ^ 2 + x ^ 2 by positivity)
  have sy := Real.sq_sqrt (show 0 ≤ m ^ 2 + y ^ 2 by positivity)
  have sq := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ xy hx (by norm_num : 2 ≠ 0))
    (sq_pos_of_pos mass)
  have sqCmp : (x * Real.sqrt (m ^ 2 + y ^ 2)) ^ 2 <
      (y * Real.sqrt (m ^ 2 + x ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, sx, sy]
    nlinarith only [sq]
  by_contra! opp
  have left : 0 ≤ y * Real.sqrt (m ^ 2 + x ^ 2) := mul_nonneg (hx.trans xy.le) ep.le
  exact (not_lt_of_ge (pow_le_pow_left₀ left opp 2)) sqCmp

/-- The integral of tangential speed is the magnetic kinetic work when
the tangential momentum increases by a given amount (in units c = 1). -/
theorem ordered_magnetic_work {m a b k : ℝ} (mass : 0 < m) (ap : 0 ≤ a)
    (radii : a < b) (increment : 0 ≤ k)
    (low : IntervalIntegrable (fun u => (a + u) / Real.sqrt (m ^ 2 + (a + u) ^ 2))
      MeasureTheory.volume 0 k)
    (high : IntervalIntegrable (fun u => (b + u) / Real.sqrt (m ^ 2 + (b + u) ^ 2))
      MeasureTheory.volume 0 k) :
    (∫ u in (0 : ℝ)..k, (a + u) / Real.sqrt (m ^ 2 + (a + u) ^ 2)) ≤
      ∫ u in (0 : ℝ)..k, (b + u) / Real.sqrt (m ^ 2 + (b + u) ^ 2) := by
  apply intervalIntegral.integral_mono_on increment low high
  intro u hu
  exact (tangential_speed_mono mass (add_nonneg ap hu.1) (by linarith)).le

/-- Rationalizing the mass shell gives the exact energy remaining for normal motion. -/
theorem normal_energy {m a h : ℝ} (mass : 0 < m) :
    Real.sqrt (m ^ 2 + a ^ 2 + h ^ 2) - Real.sqrt (m ^ 2 + a ^ 2) =
      h ^ 2 / (Real.sqrt (m ^ 2 + a ^ 2 + h ^ 2) + Real.sqrt (m ^ 2 + a ^ 2)) := by
  have pos : 0 < Real.sqrt (m ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  apply (eq_div_iff (ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) pos))).2
  nlinarith only [Real.sq_sqrt (show 0 ≤ m ^ 2 + a ^ 2 + h ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ m ^ 2 + a ^ 2 by positivity)]

/-- Tangential magnetic work at the high radius is at least the work at the low radius.
At the former turning depth, the low flight is strictly inside its allowed region
for the same electric potential, without comparing the two electric works in magnitude. -/
theorem detector_covers_turn {electric lowWork highWork lowHead highHead : ℝ}
    (ordered : lowWork ≤ highWork) (head : highHead < lowHead)
    (highTurn : electric + highWork = highHead) : electric + lowWork < lowHead := by linarith

/-- Conserved total energy gives equal kinetic energy at contacts on one equipotential. -/
theorem same_wall_energy {initial final q potential : ℝ}
    (conserved : initial + q * potential = final + q * potential) : initial = final := by linarith

/-- Under inward restoring force at least F, integrating p_n(t) ≤ h - Ft
and v_n ≤ p_n/m until the turn bounds its maximum possible depth. -/
theorem turning_bound {d h F m t : ℝ} (restoring : 0 < F)
    (kinematic : d * m ≤ h * t - F * t ^ 2 / 2) : 2 * F * m * d ≤ h ^ 2 := by
  nlinarith only [mul_le_mul_of_nonneg_left kinematic restoring.le, sq_nonneg (h - F * t)]

/-- A neutral material on a wall with two different mean curvatures forces a common
distance-only potential to have zero slope and second derivative there. -/
theorem neutral_curvature {h₁ h₂ slope second : ℝ} (different : h₁ ≠ h₂)
    (at₁ : second + h₁ * slope = 0) (at₂ : second + h₂ * slope = 0) :
    slope = 0 ∧ second = 0 := by
  have eq : (h₁ - h₂) * slope = 0 := by linarith
  have zero := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr different)
  exact ⟨zero, by simpa [zero] using at₁⟩

/-- Full separation up to the given density still leaves a small field in the first 3 nm. -/
theorem gauss_cap {field : ℝ}
    (integrated : field * (0.99 * 8.85e-12) ≤ 1.01 * 3e-9 * (6e22 * 1.603e-19)) :
    field < 3.4e6 := by linarith

/-- Producing 1.4 GV/m by 1 nm with zero gas-side field at the material requires
a peak number-density imbalance over 7e25 per cubic metre somewhere in that layer. -/
theorem charge_price {imbalance field : ℝ} (strength : 1.4e9 ≤ field)
    (gauss : field * (0.99 * 8.85e-12) ≤ 1.01 * 1e-9 * 1.603e-19 * imbalance) :
    7e25 < imbalance := by linarith

/-- A moderate electron detector cannot reach the back of the 3 nm Gauss estimate. -/
theorem short_electron_detector {h d t arc : ℝ} (normal : 0 ≤ h) (hcap : h < 1.22e-25)
    (depth : 2 * (1.602e-19 * 2.8e7) * 9.109e-31 * d ≤ h ^ 2)
    (time : (1.602e-19 * 2.8e7) * t ≤ 2 * h)
    (distance : arc ≤ 6.8e6 * t) : d < 1.9e-9 ∧ t < 0.06e-12 ∧ arc < 0.41e-6 := by
  have bound := pow_lt_pow_left₀ hcap normal (by norm_num : 2 ≠ 0)
  constructor
  · linarith only [bound, depth]
  constructor <;> linarith

/-- In the monotone-sheath comparison the D detector at 0.1 mrad also returns
in a sub-picosecond flight inside a sub-micrometre patch. -/
theorem deuteron_detector {t arc : ℝ} (time : 1.602e-19 * 4.9 * 1.08e5 * t ≤ 2 * 3.67e-26)
    (distance : arc ≤ 1.11e5 * t) : t < 0.87e-12 ∧ arc < 0.10e-6 := by
  constructor <;> linarith

/-- A mildly relativistic low probe has more available normal kinetic energy
than the high plateau, even for the small deuteron probe angle. These are
the squared normal momenta after cancelling the common rest-mass factor. -/
theorem ordered_headroom {high low : ℝ} (hh : high ≤ (9.6e-27) ^ 2)
    (lh : (3.6e-26) ^ 2 / 1.01 ≤ low) : high < low := by linarith

end PlasmaLean.Design.ElectrostaticEdgeBarrier
