/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CanonicalBelt

/-! # Momentum stored between a shaped material wall and an inner section

Quantities integrated over the collar are normalized by material area.
The geometric and transport reduction in N-398 provides the hypotheses.
-/

public section
namespace PlasmaLean.Design.CurvedBeltMomentum

/-- The compact portion of the crossing-electron integral has room for
mollification, the cold mixing weight and in-flight survival. -/
theorem crossing_reserve {ideal smooth weight survival gamma stress : ℝ}
    (belt : 0.154 ≤ ideal) (mollified : 0.999 ≤ smooth)
    (cold : 0.999 ≤ weight) (survived : 0.999 ≤ survival)
    (relativistic : 0 < gamma) (slow : gamma ≤ 1.001)
    (crossings : smooth * weight * survival * ideal / gamma ≤ stress) :
    0.153 < stress := by
  have low : 0.999 * 0.999 * 0.999 * 0.154 ≤ smooth * weight * survival * ideal := by
    gcongr
  have scaled := (div_le_iff₀ relativistic).mp crossings
  by_contra! failed
  have upper : stress * gamma ≤ 0.153 * 1.001 :=
    (mul_le_mul_of_nonneg_right failed relativistic.le).trans
      (mul_le_mul_of_nonneg_left slow (by norm_num))
  linarith

/-- Integrated normal stress dominates the effect of volume curvature and
the tilt of the variable-depth section. All terms here are in pascals. -/
theorem curved_stress_surplus {unit inner wall geometric : ℝ}
    (si : 0.143 ≤ unit) (crossing : 0.999 * 0.153 * unit ≤ inner)
    (material : wall ≤ 0.1517 * unit) (errors : geometric ≤ 0.00004) :
    0.00012 < inner - wall - geometric := by linarith

/-- A positive tensor with bounded trace gives a uniform operator-norm
estimate when expressed as a sum of directional positive eigenvalues. -/
theorem tensor_contraction_budget {κ trace a b c h₁ h₂ h₃ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a + b + c = trace)
    (first : |h₁| ≤ κ) (second : |h₂| ≤ κ) (third : |h₃| ≤ κ) :
    |a * h₁ + b * h₂ + c * h₃| ≤ trace * κ := by
  calc
    _ ≤ |a * h₁ + b * h₂| + |c * h₃| := abs_add_le _ _
    _ ≤ |a * h₁| + |b * h₂| + |c * h₃| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = a * |h₁| + b * |h₂| + c * |h₃| := by
      simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
    _ ≤ a * κ + b * κ + c * κ := by gcongr
    _ = trace * κ := by rw [← sum]; ring

/-- Total change of the signed, material-area-averaged normal momentum
fits into twice the finite capacity of the collar. -/
theorem collar_impulse_bound {start finish : ℝ}
    (a : |start| ≤ 11000 * 1.001 * (1.7 / 10 ^ 9))
    (b : |finish| ≤ 11000 * 1.001 * (1.7 / 10 ^ 9)) :
    start - finish ≤ 2 * 11000 * 1.001 * (1.7 / 10 ^ 9) := by
  linarith [(abs_le.mp a).2, (abs_le.mp b).1]

/-- The available momentum excludes a duration of 0.32 seconds after
first flight when the projected force vanishes. -/
theorem no_force_duration {duration change : ℝ}
    (balance : 0.00012 * duration ≤ change)
    (capacity : change ≤ 2 * 11000 * 1.001 * (1.7 / 10 ^ 9)) :
    duration < 0.32 := by linarith

/-- Neutron recoil or a different force must supply a signed impulse to
the tested collar if the prescribed trace persists for the full gate. -/
theorem gate_source_floor {duration change impulse : ℝ}
    (postFlight : 1.5 - 8 / 10 ^ 12 - 10 / 10 ^ 15 ≤ duration)
    (balance : 0.00012 * duration ≤ change + impulse)
    (capacity : change ≤ 2 * 11000 * 1.001 * (1.7 / 10 ^ 9)) :
    0.00014 < impulse := by linarith

end PlasmaLean.Design.CurvedBeltMomentum
