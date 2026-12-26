/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.InitialPressureSplit
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Core pressure and volume-mean pressure at ignition

The mean uses the specular pressure-moment ledger. A tangential Neumann test
relates that mean to an interior core measurement on a conducting vessel.
Time is in seconds and the numerical pressures are in SI units.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GlobalIgnitionBalance
open Set Filter MeasureTheory
open scoped Topology

/-- The Neumann forcing integrates to zero on a normalized gas volume. -/
theorem neumann_compatibility {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (core : X → ℝ) (hi : Integrable core μ)
    (normalized : ∫ x, core x ∂μ = 1) :
    ∫ x, core x - 1 ∂μ = 0 := by
  rw [integral_sub hi (integrable_const _), normalized]
  simp

/-- Magnetic and isotropic pressure tractions have zero pairing with a
tangential multiplier when the field is tangent to the wall. -/
theorem conducting_traction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B n ξ : V) (μ p : ℝ) (flux : inner ℝ B n = 0) (tangent : inner ℝ n ξ = 0) :
    inner ℝ (((inner ℝ B n / μ) • B) - ((‖B‖ ^ 2 / (2 * μ) + p) • n)) ξ = 0 := by
  simp [real_inner_smul_left, flux, tangent]

/-- The PEC energy estimate puts the quadratic stress below time squared
times a vanishing budget. The separately tested linear Faraday pairing
also has zero second-order coefficient. -/
theorem weak_magnetic_curvature (linear quadratic budget : ℝ → ℝ)
    (faraday : Tendsto (fun t => linear t / t ^ 2) (𝓝[>] 0) (𝓝 0))
    (small : Tendsto budget (𝓝[>] 0) (𝓝 0))
    (energy : ∀ᶠ t in 𝓝[>] (0 : ℝ), |quadratic t| ≤ t ^ 2 * budget t) :
    Tendsto (fun t => (linear t + quadratic t) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have habs : Tendsto (fun t => |quadratic t / t ^ 2|) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ small
    filter_upwards [energy, self_mem_nhdsWithin] with t ht hp
    have pos : 0 < t := hp
    rw [abs_div, abs_of_pos (sq_pos_of_pos pos)]
    exact (div_le_iff₀ (sq_pos_of_pos pos)).mpr (by simpa only [mul_comm] using ht)
  have hq : Tendsto (fun t => quadratic t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  simpa only [add_div, zero_add] using faraday.add hq


/-- In the exchange region the temperature tilts the accepted 15 keV fuel
density by at most the chord on its whole energy window. -/
theorem accepted_ratio {z k : ℝ} (low : 0 ≤ z) (high : z ≤ 1)
    (energy : k ≤ 200) (energyPos : 0 ≤ k) :
    Real.exp (k * (1 / 15 - 1 / (15 + z))) ≤ 1 + 2 * z := by
  have denom : 0 < 15 + z := by linarith
  have small : 1 / 15 - 1 / (15 + z) ≤ z / 225 := by
    field_simp
    nlinarith [sq_nonneg z]
  have scaled := mul_le_mul_of_nonneg_left small energyPos
  have exponent : k * (1 / 15 - 1 / (15 + z)) ≤ z := by
    nlinarith [mul_le_mul_of_nonneg_right energy low]
  have chord := (convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr high) low (show 1 - z + z = 1 by ring))
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at chord
  have upper : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have coeff := mul_le_mul_of_nonneg_left upper low
  linarith [Real.exp_le_exp.mpr exponent]

/-- Heat-capacity and charged-energy bounds on the exchange target,
in keV per accepted event, relative to the actual hot pressure source. -/
theorem target_rate {event S gain z : ℝ} (events : 0 ≤ event) (low : z ≤ 1)
    (hot : event * ((2 / 3 : ℝ) * (3420 - 6.1 - 400)) ≤ S)
    (ledger : gain ≤ (1 - z) * event * ((4110 + 96) / 1.5)) :
    gain ≤ 1.4 * (1 - z) * S := by
  have h := mul_le_mul_of_nonneg_left hot (sub_nonneg.mpr low)
  nlinarith [mul_nonneg (sub_nonneg.mpr low) events]

/-- The temporary source surplus has a uniform bound independent of
spatial derivatives of the exchange and of its physical width. -/
theorem active_excess {z S ν gain Rp g H : ℝ} (pos : 0 ≤ S) (rate : 0 ≤ ν)
    (rateCap : ν ≤ 10) (thermal : gain ≤ 1.4 * (1 - z) * S)
    (reaction : Rp ≤ 4 * ν * z * (1 - z) * S) (source : g = ν * (gain - S) + Rp)
    (core : -0.23 * S ≤ H) : g - H ≤ 8.46 * S := by
  have parabola : 1.4 * (1 - z) - 1 + 4 * z * (1 - z) ≤ 0.8225 := by
    nlinarith [sq_nonneg (z - 0.325)]
  have h₁ := mul_le_mul_of_nonneg_left thermal rate
  have h₂ := mul_le_mul_of_nonneg_right parabola (mul_nonneg rate pos)
  have h₃ := mul_le_mul_of_nonneg_right rateCap pos
  nlinarith only [h₁,h₂,h₃,source,reaction,core,pos]

/-- Any matched inactive cell has a deficit even with allowed reactions
from freshly scattered parents. A fuel-free cell has zero such source. -/
theorem inactive_deficit {S ν Rp g H : ℝ} (slope : 169000 < S) (rate : 0.35 ≤ ν)
    (collision : Rp ≤ 0.3 * ν) (source : g = -(ν * S) + Rp)
    (core : -0.23 * S ≤ H) : g - H ≤ -(0.119 * S) := by
  have h := mul_nonneg (sub_nonneg.mpr rate) (show 0 ≤ S - 0.3 by linarith)
  nlinarith only [h,slope,collision,source,core]

/-- Integrate the local inequalities on the actual normalized gas measure.
The hot core and any ordinary hot background have zero excess. -/
theorem volume_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (active inactive : Set X)
    (ha : MeasurableSet active) (hi : MeasurableSet inactive)
    (g : X → ℝ) (hg : Integrable g μ) (H S : ℝ)
    (localBound : ∀ᵐ x ∂μ, g x - H ≤ active.indicator (fun _ => 8.46 * S) x -
      inactive.indicator (fun _ => 0.119 * S) x) :
    (∫ x, g x ∂μ) - H ≤ (μ.real active * 8.46 - μ.real inactive * 0.119) * S := by
  have cmp := integral_mono_ae (hg.sub (integrable_const _))
    (((integrable_const _).indicator ha).sub ((integrable_const _).indicator hi)) localBound
  change (∫ x, g x - H ∂μ) ≤ (∫ x, active.indicator (fun _ => 8.46 * S) x -
    inactive.indicator (fun _ => 0.119 * S) x ∂μ) at cmp
  rw [integral_sub hg (integrable_const _),
    integral_sub ((integrable_const _).indicator ha) ((integrable_const _).indicator hi),
    integral_indicator_const _ ha, integral_indicator_const _ hi] at cmp
  simpa [integral_const, smul_eq_mul, sub_mul, mul_assoc] using cmp

/-- A source-compensating region needs positive volume relative to all
the inactive gas, even if the latter is finely divided. -/
theorem required_active_volume {a c S : ℝ} (pos : 0 < S)
    (balance : 0 ≤ (8.46 * a - 0.119 * c) * S) : 0.119 * c ≤ 8.46 * a := by
  exact sub_nonneg.mp <| nonneg_of_mul_nonneg_left balance pos

/-- The equal-hot-volume example gives a strict finite acceleration
separation independently of the minor or major radius. -/
theorem staged_volume_gap {a c S H mean : ℝ} (active : a ≤ 0.003)
    (inactive : 0.497 ≤ c) (hot : 169000 < S)
    (integrated : mean - H ≤ (a * 8.46 - c * 0.119) * S) : 5600 < H - mean := by
  have bound : a * 8.46 - c * 0.119 ≤ -0.0337 := by linarith
  have h := mul_le_mul_of_nonneg_right bound (show 0 ≤ S by linarith)
  linarith

/-- A quadratic discrepancy in the Neumann probe excludes balanced
regular time slices accumulating at ignition. -/
theorem global_force_gap {S₂ M₂ : ℝ} (residual : ℝ → ℝ)
    (gap : 5600 < S₂ - M₂)
    (trace : Tendsto (fun t => residual t / t ^ 2) (𝓝[>] 0) (𝓝 ((S₂ - M₂) / 2))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 2800 * t ^ 2 < residual t := by
  have h : (2800 : ℝ) < (S₂ - M₂) / 2 := by linarith
  filter_upwards [trace (Ioi_mem_nhds h), self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  exact (lt_div_iff₀ (sq_pos_of_pos pos)).mp ht

end PlasmaLean.Design.GlobalIgnitionBalance
