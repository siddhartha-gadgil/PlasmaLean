/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicIsobaricSlab

/-! # Normal stress of wall-hitting cyclotron orbits

Momentum is in units of the inner belt radius. The integral enclosure for
the selected wall trace is the exact rational lower sum recorded in N-394.
-/

public section
namespace PlasmaLean.Design.CanonicalBelt

/-- Conservation of transverse momentum radius and the tangential canonical
momentum determines the normal momentum at the section. -/
theorem section_normal_square {normal wallNormal tangent wallTangent depth : ℝ}
    (canonical : tangent + depth = wallTangent)
    (radius : normal ^ 2 + tangent ^ 2 = wallNormal ^ 2 + wallTangent ^ 2) :
    normal ^ 2 = wallNormal ^ 2 + 2 * depth * wallTangent - depth ^ 2 := by
  rw [← canonical] at radius ⊢
  linarith only [radius]

/-- On a wall-invisible orbit the squared normal momentum is bounded by
twice the penetration times the transverse momentum radius. -/
theorem invisible_normal_square {normal tangent radius depth : ℝ}
    (orbit : normal ^ 2 + tangent ^ 2 = radius ^ 2)
    (inside : |tangent| ≤ radius) (beyond : radius ≤ tangent + depth) :
    normal ^ 2 ≤ 2 * depth * radius := by
  have lower := (abs_le.mp inside).1
  have upper := (abs_le.mp inside).2
  calc
    normal ^ 2 = (radius - tangent) * (radius + tangent) := by nlinarith
    _ ≤ (radius - tangent) * (2 * radius) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ depth * (2 * radius) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = _ := by ring

/-- Even when the wall trace sees none of the invisible orbits, neutrality
and the spin occupation bound give a uniform count from a finite pressure. -/
theorem charged_count_bound {electrons ions occupied tail pressure cost : ℝ}
    (neutral : ions ≤ electrons) (split : electrons ≤ occupied + tail)
    (positive : 0 < cost) (moment : cost * tail ≤ 3 * pressure) :
    electrons + ions ≤ 2 * (occupied + 3 * pressure / cost) := by
  have := (le_div_iff₀ positive).2 (mul_comm tail cost ▸ moment)
  linarith

/-- The isotropic ion balls, as a fraction of the electron stress unit.
Each ion ball's radius is below 2.11 times the inner belt radius. -/
theorem cold_ion_stress {radiusRatio : ℝ} (pos : 0 ≤ radiusRatio)
    (size : radiusRatio ^ 3 ≤ 0.98 * 19 / 2) :
    radiusRatio ^ 5 / (15 * 0.98) * (1 / 3600 + 1 / 5300) < 0.0014 := by
  have h : radiusRatio ≤ 2.11 := by
    by_contra! large
    have cube := pow_lt_pow_left₀ large (by norm_num : (0 : ℝ) ≤ 2.11) (by decide : 3 ≠ 0)
    linarith
  calc
    radiusRatio ^ 5 / (15 * 0.98) * (1 / 3600 + 1 / 5300) ≤
        (2.11 : ℝ) ^ 5 / (15 * 0.98) * (1 / 3600 + 1 / 5300) := by
      gcongr
    _ < 0.0014 := by norm_num

/-- Positive invisible populations can only increase the interior stress.
The tolerance on each side includes compact smoothing and the rare shell. -/
theorem positive_stress_gap {wall inside visible : ℝ}
    (material : wall ≤ 0.15 + 0.0014 + 0.0003)
    (crossing : 0.999 * 0.154 / 1.001 - 0.0003 ≤ visible)
    (positive : visible ≤ inside) :
    wall + 0.0016 < inside := by linarith

/-- The normal momentum equation for a current-free slab forces equality
between the material and the interior section, contrary to the gap. -/
theorem no_current_free_lift {wall inside normalForce : ℝ}
    (gap : wall < inside) (balance : inside - wall = normalForce) :
    normalForce ≠ 0 := by linarith

/-- Cauchy–Schwarz and the energy budget give a uniform momentum capacity
in SI units over the finite-pressure gate. -/
theorem momentum_budget {stored energy massDensity : ℝ}
    (energyNonneg : 0 ≤ energy) (massBound : massDensity ≤ 14)
    (energyBound : energy ≤ 4200000)
    (moment : stored ≤ Real.sqrt (2 * massDensity * energy) + energy / 299000000) :
    stored < 11000 := by
  have product : 2 * massDensity * energy ≤ 28 * 4200000 := by
    calc
      2 * massDensity * energy ≤ 28 * energy :=
        mul_le_mul_of_nonneg_right (by linarith) energyNonneg
      _ ≤ _ := by linarith
  have root : Real.sqrt (2 * massDensity * energy) < 10900 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  linarith

/-- The interval impulse is at most twice the momentum that can be stored
in a layer of the indicated physical thickness. -/
theorem finite_residence {duration gain impulse : ℝ}
    (nonnegative : 0 ≤ duration) (excess : 0.00022 ≤ gain)
    (integrated : gain * duration ≤ impulse)
    (capacity : impulse ≤ 2 * 11000 * (1.7 / 10 ^ 9)) :
    duration < 0.18 := by
  have lhs := mul_le_mul_of_nonneg_right excess nonnegative
  linarith

end PlasmaLean.Design.CanonicalBelt
