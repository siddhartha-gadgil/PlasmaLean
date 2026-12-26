/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CorePressureWindow
public import PlasmaLean.Design.SynchronizedBuffer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Full-gate control of the homogeneous fuel-free buffer

The time enclosure uses a positive thermal-age recursion. The microscopic
quadrature and the physical interpretation of the kinetic moments are given
in N404. Pressure is measured in Pa; individual energies are in keV.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FullBufferTracking

open Set MeasureTheory

/-- Difference between the proper-velocity vectors and between their
Lorentz factors, written in terms of their squared norms and scalar product. -/
theorem relative_identity {gD gT uD2 uT2 dot : ℝ}
    (d : gD ^ 2 = 1 + uD2) (t : gT ^ 2 = 1 + uT2) :
    2 * (gD * gT - 1 - dot) = (uD2 + uT2 - 2 * dot) - (gD - gT) ^ 2 := by
  linarith [sq_sub_sq gD gT, show (gD - gT) ^ 2 = gD ^ 2 - 2 * gD * gT + gT ^ 2 by ring]

/-- The accepted invariant CM energy is very close to the classical relative
energy. The 90 keV support is used before removing the incident restrictions. -/
theorem relative_energy {E cm loss den : ℝ} (ep : 0 ≤ E) (cp : 0 ≤ cm)
    (lost : 0 ≤ loss) (lipschitz : loss ≤ 0.015 ^ 2)
    (small : 1 ≤ den) (large : den ≤ 1 + 90 / (2 * 4680000))
    (identity : cm * den = E * (1 - loss)) : 0.99976 * E ≤ cm ∧ cm ≤ E := by
  have low := mul_le_mul_of_nonneg_left (show 1 - 0.015 ^ 2 ≤ 1 - loss by linarith) ep
  have high := mul_le_mul_of_nonneg_left large cp
  constructor
  · linarith
  · linarith only [identity, mul_le_mul_of_nonneg_left small cp, mul_nonneg ep lost]

/-- The increase in CM alpha kinetic energy relative to its zero excess
value is at most half the incoming CM excess. -/
theorem cm_alpha_increment {increment excess massTerm : ℝ} (positive : 0 ≤ excess)
    (mass : 0 ≤ massTerm) (difference : increment = excess / 2 * (1 - massTerm)) :
    increment - excess ≤ 0 := by nlinarith only [positive, difference, mul_nonneg positive mass]

/-- Numerical rest masses are in MeV. This is the zero-excess alpha kinetic energy. -/
theorem alpha_deposition {K net : ℝ}
    (masses : K ≤ ((4684.535 - 3727.379) ^ 2 - 939.565 ^ 2) / (2 * 4684.53))
    (recoil : net ≤ K) : 1000 * net < 3562 := by linarith

/-- The heat capacity of each charged species is at least 3/2. Subtraction at
the actual launch temperature avoids an offset in the thermal-age comparison. -/
theorem warm_source_limit {θ b : ℝ} (warm : 15 ≤ θ) (small : b ≤ 0.045)
    (energy : 1.5 * (4 - b) * (θ - 15) ≤ (3562 + 22.502) * b) :
    θ ≤ 15 + 605 * b := by
  have product := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr warm)
  nlinarith only [warm, energy, product]

/-- Replacing an independent thermal label by a hotter label with a larger
probability increases the expected positive pair-rate upper table. -/
theorem refresh_order {a b initial mixed fresh : ℝ} (lo : 0 ≤ a) (order : a ≤ b)
    (hi : b ≤ 1) (first : 2 * initial ≤ mixed) (last : mixed ≤ 2 * fresh) :
    (1 - a) ^ 2 * initial + a * (1 - a) * mixed + a ^ 2 * fresh ≤
    (1 - b) ^ 2 * initial + b * (1 - b) * mixed + b ^ 2 * fresh := by
  have fac : 0 ≤ (b - a) / 2 * ((2 - a - b) * (mixed - 2 * initial) +
      (a + b) * (2 * fresh - mixed)) := by
    have h₁ : 0 ≤ 2 - a - b := by linarith
    have h₂ : 0 ≤ a + b := by linarith
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg h₁ (by linarith))
      (mul_nonneg h₂ (by linarith)))
  linarith only [fac]

/-- A single parent's positive refresh envelope keeps at least this fraction
of the unattenuated thermal mixture. -/
theorem survivor_fraction {b t : ℝ} (small : b ≤ 0.045) (age : t ≤ 1.5) :
    0.955 * 0.865 ≤ (1 - b) * Real.exp (-(0.09 * t)) := by
  have h : 0.865 ≤ Real.exp (-(0.09 * t)) := by
    linarith only [age, Real.add_one_le_exp (-(0.09 * t))]
  exact mul_le_mul (by linarith) h (by norm_num) (by linarith)

/-- The clipped two-temperature lower response gives a strictly positive
burn clock despite depletion. -/
theorem burn_floor {s rate : ℝ} (survive : 0.955 * 0.865 ≤ s)
    (product : 0.005 * 1.749 * s ^ 2 ≤ rate) : 0.0059 < rate := by
  have sq := pow_le_pow_left₀ (by norm_num : 0 ≤ (0.955 : ℝ) * 0.865) survive 2
  linarith

/-- The actual pressure derivative is positive on the entire gate even if
the matched distribution has a somewhat larger mass-shell defect. -/
theorem hot_slope {bRate defect targetDefect nuclear slope : ℝ} (burn : 0.0059 ≤ bRate)
    (actual : 0 ≤ defect) (target : targetDefect ≤ 15.4)
    (birth : (3020 - 6.1) * bRate ≤ nuclear)
    (ledger : slope = (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 *
      (nuclear + defect - targetDefect)) : 12000 < slope := by linarith

/-- The retained electron defect at launch and the finite warm-burn
certificate give enough pressure room for the original fuel-free target. -/
theorem tracking_room {b halfTrace pressure : ℝ} (burn : b ≤ 24942126161 / 1e12)
    (half : halfTrace ≤ 90.001 + 3562 * b)
    (readout : pressure = (2 / 3 : ℝ) * 5e19 * 1.602176634e-16 * halfTrace) :
    pressure < 955137 := by linarith

/-- On the specified finite gate, the control is a nonnegative instantaneous
rate whose actual time integral realizes the entire hot pressure curve. -/
theorem full_tracking {P : ℝ} (capacity : 959000 ≤ P) (hot slope : ℝ → ℝ)
    (launch : hot 0 = 480652.9902)
    (room : ∀ t ∈ Icc 0 1.5, hot t < 955137)
    (derivative : ∀ t ∈ Icc 0 1.5, HasDerivAt hot (slope t) t)
    (raising : ∀ t ∈ Icc 0 1.5, 0 ≤ slope t)
    (continuousRate : ContinuousOn slope (Icc 0 1.5)) :
    ∃ rate : ℝ → ℝ, (∀ t ∈ Icc 0 1.5, 0 ≤ rate t) ∧
      ∀ t ∈ Icc 0 1.5, SynchronizedBuffer.pressure P 480652.9902
        (∫ s in (0 : ℝ)..t, rate s) = hot t := by
  let rate := fun t => slope t / (P - hot t)
  have below (t : ℝ) (h : t ∈ Icc 0 1.5) : hot t < P := (room t h).trans_le (by linarith)
  refine ⟨rate, fun t ht => div_nonneg (raising t ht) (sub_nonneg.mpr (below _ ht).le), ?_⟩
  intro t ht
  have kept : uIcc 0 t ⊆ Icc 0 (1.5 : ℝ) := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have ch : ContinuousOn hot (Icc 0 1.5) :=
    fun x hx => (derivative x hx).continuousAt.continuousWithinAt
  have cr : ContinuousOn rate (Icc 0 1.5) :=
    continuousRate.div (continuousOn_const.sub ch) (fun x hx => (sub_pos.mpr (below x hx)).ne')
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => SynchronizedBuffer.matchingDepth P 480652.9902 (hot x))
    (f' := rate) (a := 0) (b := t)
    (fun x hx => SynchronizedBuffer.control_rate (below x (kept hx)) (derivative x (kept hx)))
    (cr.mono kept).intervalIntegrable
  rw [launch] at ft
  have start : SynchronizedBuffer.matchingDepth P 480652.9902 480652.9902 = 0 := by
    simp [SynchronizedBuffer.matchingDepth]
  rw [start, sub_zero] at ft
  rw [ft]
  exact SynchronizedBuffer.pressure_of_matchingDepth (by linarith) (below t ht)

end PlasmaLean.Design.FullBufferTracking
