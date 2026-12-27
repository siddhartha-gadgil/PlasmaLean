/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrophaseDensity
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Unrestricted angular distributions at a cold material wall

A finite energy cutoff regularizes the logarithmic grazing volume. The
semiclassical electron ceiling and raw thermometer control the remaining
tail. Both the proof and its near-saturating example use the gross incident
power in the material frame.
-/

public section
namespace PlasmaLean.Design.WallCountCapacity

open MeasureTheory Set

/-- Electron count supported by a given incidence/temperature pair. Both
multipliers are free and the result also applies on wall-event product space. -/
theorem count_dual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f cost w : X → ℝ) {g a b temp q n : ℝ}
    (cap : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : Integrable f μ) (hc : Integrable (fun x => cost x * f x) μ)
    (hw : Integrable (fun x => w x * f x) μ)
    (hp : Integrable (fun x => max (1 + b * temp - a * cost x - b * w x) 0) μ)
    (count : ∫ x, f x ∂μ = n) (flux : ∫ x, cost x * f x ∂μ ≤ q)
    (cold : ∫ x, w x * f x ∂μ ≤ temp * n) :
    n ≤ a * q + g * ∫ x, max (1 + b * temp - a * cost x - b * w x) 0 ∂μ := by
  have lhs := ((hi.const_mul (1 + b * temp)).sub (hc.const_mul a)).sub (hw.const_mul b)
  have cmp := integral_mono_ae lhs (hp.const_mul g) (by
    filter_upwards [cap] with x hx
    change (1 + b * temp) * f x - a * (cost x * f x) - b * (w x * f x) ≤ _
    calc
      _ = (1 + b * temp - a * cost x - b * w x) * f x := by ring
      _ ≤ max (1 + b * temp - a * cost x - b * w x) 0 * f x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hx.1
      _ ≤ max (1 + b * temp - a * cost x - b * w x) 0 * g :=
        mul_le_mul_of_nonneg_left hx.2 (le_max_right _ _)
      _ = _ := mul_comm _ _)
  simp only [Pi.sub_apply] at cmp
  have base : Integrable (fun x => (1 + b * temp) * f x - a * (cost x * f x)) μ :=
    (hi.const_mul _).sub (hc.const_mul _)
  rw [integral_sub base (hw.const_mul b), integral_sub (hi.const_mul _) (hc.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, count] at cmp
  nlinarith only [cmp, mul_le_mul_of_nonneg_left flux ha, mul_le_mul_of_nonneg_left cold hb]

/-- Angularly integrated positive deficit inside the full-angle sublevel. -/
theorem filled_directions (u s : ℝ) :
    (∫ z in (0 : ℝ)..1, u - s * z) = u - s / 2 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp
  ring

/-- Outside the ball only the grazing directions contribute to the deficit. -/
theorem belt_directions {u s : ℝ} (hs : 0 < s) :
    (∫ z in (0 : ℝ)..(u / s), u - s * z) = u ^ 2 / (2 * s) := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2 ≠ 0)]
  field_simp
  ring

/-- Integrated radial penalty, with the split radius fixed by the dual trial. -/
theorem radial_penalty {m r u logRatio : ℝ} (hm : 0 < m)
    (split : r ^ 3 = 4 * m ^ 2 * u) :
    u * r ^ 3 / 3 - r ^ 6 / (48 * m ^ 2) + 2 * m ^ 2 * u ^ 2 * logRatio =
      (4 / 3) * m ^ 2 * u ^ 2 * (3 / 4 + (3 / 2) * logRatio) := by
  rw [show r ^ 6 = (r ^ 3) ^ 2 by ring, split]
  field_simp
  ring

/-- A rational upper bound for the cutoff-to-belt phase-volume logarithm. -/
theorem trial_log {z : ℝ} (hz : 0 < z) (upper : z ≤ 8e11) : Real.log z < 27.5 := by
  have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71)
    (show 2.71 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 55
  rw [← Real.exp_natCast_mul] at e
  norm_num at e
  apply (Real.log_lt_iff_lt_exp hz).mpr
  by_contra! h
  have sq := pow_le_pow_left₀ (Real.exp_pos _).le (h.trans upper) 2
  rw [← Real.exp_natCast_mul] at sq
  norm_num at sq
  linarith

/-- At 5 keV the kinetic-energy hemisphere cost retains this fraction of
its nonrelativistic value below the cutoff. -/
theorem cutoff_weight {γ : ℝ} (pos : 0 < γ) (cutoff : γ ≤ 103 / 102) :
    0.985 ≤ 2 / (γ * (γ + 1)) := by
  apply (le_div_iff₀ (mul_pos pos (by linarith))).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr cutoff)
    (show 0 ≤ 103 / 102 + γ + 1 by linarith)]

/-- The trial bound holds for every angular distribution and density. -/
theorem density_ceiling {n low q : ℝ} (cap : q ≤ 600)
    (tail : 0.9697 * n ≤ low)
    (dual : low ≤ q / (0.985 * 2.14e-20) + 9.56e40 * 2.14e-20 * (3 / 4 + 27.5 / 2)) :
    n < 6e22 := by
  norm_num at dual
  linarith

theorem measured_pressure_ceiling {n p : ℝ} (count : n < 6e22)
    (coldNeutral : p ≤ (2 * 100 * 1.602176634e-19) * n) :
    p < 1922612 := by linarith

/-- Power and thermometer margins at the larger constructive density.
The angular belt and the tail shell use separate, disjoint radial supports. -/
theorem belt_margins {ball Q coldMeanK P : ℝ} (power : ball < 8060)
    (belt : Q ≤ ball * (1 + 6 * 8.75) / (0.98 * (1 + 3 * 8.75) ^ 2))
    (energy : coldMeanK < 132) (pressure : P ∈ Icc (1.57e6 : ℝ) 1.775e6) :
    Q < 593 ∧ (2/3) * coldMeanK * (2 * 5.55e22 * 1.602176634e-19) < P ∧
      P < (2 * 5.55e22 * 100 * 1.602176634e-19) := by
  norm_num at belt
  refine ⟨by linarith, ?_, ?_⟩ <;> linarith [pressure.1, pressure.2]

end PlasmaLean.Design.WallCountCapacity
