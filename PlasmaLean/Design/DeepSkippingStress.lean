/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.AlphaRecoilIncidence
public import PlasmaLean.Design.CanonicalBelt
import Mathlib.Tactic

/-! # An interior stress test for the four-box ion trace

Velocities in the box formulas are momentum divided by the ion rest mass.
Physical stress uses the relativistic denominator separately.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DeepSkippingStress

open MeasureTheory

/-- Minimum section speed on a full finite box, using the conserved
tangential canonical momentum and transverse energy. -/
theorem box_crossing {wall tangent shift inner wallMin tangentMin shiftMin shiftMax cap : ℝ}
    (wm : 0 ≤ wallMin) (wx : wallMin ≤ wall) (yl : 0 ≤ tangentMin)
    (wy : tangentMin ≤ tangent) (kl : 0 ≤ shiftMin) (lo : shiftMin ≤ shift)
    (hi : shift ≤ shiftMax) (pos : 0 ≤ inner)
    (canonical : inner ^ 2 = wall ^ 2 + 2 * shift * tangent - shift ^ 2)
    (numbers : cap ^ 2 ≤ wallMin ^ 2 + 2 * shiftMin * tangentMin - shiftMax ^ 2) :
    cap ≤ inner := by
  have x := pow_le_pow_left₀ wm wx 2
  have y := mul_le_mul lo wy yl (kl.trans lo)
  have k := pow_le_pow_left₀ (kl.trans lo) hi 2
  by_contra! small
  have sq := pow_lt_pow_left₀ small pos (by norm_num : 2 ≠ 0)
  linarith

/-- The complete D/T box widths leave these outward and inward section
speeds at dimensionless depth 10. -/
theorem shallow_boxes :
    (82 : ℝ) ^ 2 ≤ 13.9 ^ 2 + 2 * 12.9 * 260 - 13.1 ^ 2 ∧
    (67 : ℝ) ^ 2 ≤ 11.3 ^ 2 + 2 * 8.6 * 260 - 8.8 ^ 2 := by norm_num

/-- At depth 160 both favorable species are still on their first
increasing-normal-momentum branch. -/
theorem deep_boxes :
    (253 : ℝ) ^ 2 ≤ 13.9 ^ 2 + 2 * 207 * 260 - 209 ^ 2 ∧
    (228 : ℝ) ^ 2 ≤ 11.3 ^ 2 + 2 * 138 * 260 - 140 ^ 2 := by norm_num

/-- The cancellation of one normal factor by the section momentum
Jacobian leaves the wall-to-section product. -/
theorem crossing_jacobian {wall inner : ℝ} (transverse : 0 < inner) :
    inner ^ 2 * (wall / inner) = wall * inner := by
  field_simp

/-- On a marked cold-ion flight any reacting partner supplies at least
7.99 keV in the laboratory frame. -/
theorem partner_energy {cold partner excess : ℝ} (cut : 8 ≤ excess)
    (parents : excess ≤ cold + partner) (coldBox : cold ≤ 0.01) : 7.99 ≤ partner := by linarith

/-- Scalar pressure controls even an anisotropic tail of reacting partners. -/
theorem partner_loss {count rate : ℝ}
    (energy : (7.99 * 1.602176634e-16) * count ≤ 4.2e6)
    (microscopic : rate ≤ 1.8e-21 * count) : rate < 6 := by linarith

/-- The unrefreshed and unreacted part of the prescribed material cold
trace survives its entire first flight at unit BGK rate. -/
theorem ion_survival {dose : ℝ} (loss : dose ≤ (1 + 6) * 4.1e-8) :
    0.999 < Real.exp (-dose) := by linarith only [loss, Real.add_one_le_exp (-dose)]

/-- Both normal signs at depth 10, with the favorable tangential sign. -/
theorem shallow_stress {inner : ℝ}
    (crossing : 0.999 ^ 3 / 1.001 * (2.2e22 / 2) *
      (3.34e-27 * 13.9 * 82 + 5e-27 * 11.3 * 67) ≤ inner) :
    0.0831 < inner := by linarith

/-- At depth 160 only the first inward crossing with the favorable
tangential sign is used. All other charged stresses remain nonnegative. -/
theorem deep_stress {inner : ℝ}
    (crossing : 0.999 ^ 3 / 1.001 * (2.2e22 / 4) *
      (3.34e-27 * 13.9 * 253 + 5e-27 * 11.3 * 228) ≤ inner) :
    0.134 < inner := by linarith

/-- The actual signed collar balance has a large positive load before
any D–T reaction or other force is supplied. -/
theorem deep_surplus {inner wall error : ℝ} (inside : 0.134 ≤ inner)
    (boundary : wall ≤ 0.0511) (geometry : error ≤ 0.0002) :
    0.082 < 0.999 * inner - wall - error := by linarith

/-- The finite crossing time and the one-picosecond alpha-impact reserve
are removed from the full flat top before integrating momentum. -/
theorem required_impulse {duration change impulse : ℝ}
    (usable : 1.5 - 4.1e-8 - 1e-12 ≤ duration)
    (balance : 0.082 * duration ≤ change + impulse)
    (storage : change ≤ 2 * 11000 * 1.001 * 9e-7) : 0.103 < impulse := by linarith

/-- Without an inward source finite initial momentum is exhausted
before 242 ms after the first flights. -/
theorem unforced_duration {duration change : ℝ} (balance : 0.082 * duration ≤ change)
    (storage : change ≤ 2 * 11000 * 1.001 * 9e-7) : duration < 0.242 := by linarith

/-- The wider cap of the isotropic CM alpha law gives 45% of births
and an outward cap-mean direction. -/
theorem wider_cap :
    (∫ _z in (0.1 : ℝ)..1, (1 / 2 : ℝ)) = 0.45 ∧
    (∫ z in (0.1 : ℝ)..1, z / 2) = 0.2475 := by
  constructor
  · norm_num [intervalIntegral.integral_const]
  · simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num

/-- Magnetic deflection and signed-distance curvature cannot prevent
the outward cap from arriving within one picosecond. -/
theorem deep_alpha_flight {time speed : ℝ} (window : time ≤ 1e-12)
    (motion : 299792458 * (0.1 * 160 - 0.00012 * 165) / 3750 -
      1.7e17 * time ≤ speed) : 1.1e6 < speed := by linarith

/-- With the nuclear recoil as the entire source, just the positive-recoil
alpha first hits have this integrated material energy cost. -/
theorem alpha_energy_floor {impulse count heat : ℝ} (required : 0.103 < impulse)
    (recoil : impulse ≤ 6.7e-21 * count)
    (arrivals : 0.999 * 0.45 * 3.42 * 1.602176634e-13 * count ≤ heat) :
    3786000 < heat := by linarith

/-- Additional inward impulse needed if the actual operating heat cap holds. -/
theorem other_force {nuclear other count heat : ℝ} (required : 0.103 < nuclear + other)
    (recoil : nuclear ≤ 6.7e-21 * count)
    (arrivals : 0.999 * 0.45 * 3.42 * 1.602176634e-13 * count ≤ heat)
    (cap : heat ≤ 900) : 0.10297 < other := by linarith

/-- Failure of the original N285 contract for the maintained four-box
trace with the deeper collar tests and D–T recoil as sole bulk source. -/
theorem no_operating_pulse {V : NNReal} {h : Contract.PulseHistory 1.5}
    {duration change impulse count heat : ℝ} (usable : 1.5 - 4.1e-8 - 1e-12 ≤ duration)
    (balance : 0.082 * duration ≤ change + impulse)
    (storage : change ≤ 2 * 11000 * 1.001 * 9e-7)
    (recoil : impulse ≤ 6.7e-21 * count)
    (arrivals : 0.999 * 0.45 * 3.42 * 1.602176634e-13 * count ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have required := required_impulse usable balance storage
  linarith only [alpha_energy_floor required recoil arrivals, readout,
    AlphaRecoilIncidence.wall_contract_budget meas met]

end PlasmaLean.Design.DeepSkippingStress
