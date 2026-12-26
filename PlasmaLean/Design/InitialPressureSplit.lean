/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReactingWeakWallRefill
public import PlasmaLean.Design.IgnitionForceBalance

/-!
# Initial pressure rates of the repaired collar and the 15 keV core

The weak magnetic test separates the linear Faraday pairing from the
quadratic magnetic energy. All numerical pressures are in SI units.
-/

public section
noncomputable section
namespace PlasmaLean.Design.InitialPressureSplit

open Filter Set MeasureTheory
open scoped Topology

/-- Upper temperature in eV of the initially matched exterior gas. -/
theorem exterior_temperature {θ U : ℝ} (trace : U ≤ 3 * 480652.9902)
    (thermal : 1.5 * (2 * 1.505e22) * (θ * 1.602176634e-19) ≤ U) :
    θ < 200 := by linarith

/-- Near the exterior matching temperature every species has a small
relativistic energy correction to the three-halves law (energies in eV). -/
theorem thermal_energy {u θ m : ℝ} (positive : 0 ≤ θ) (cool : θ ≤ 200)
    (mass : 510000 ≤ m)
    (defect : u - 1.5 * θ ≤ 15 * θ ^ 2 / (8 * m - 6 * θ)) :
    u ≤ 1.501 * θ := by
  have den : 0 < 8 * m - 6 * θ := by linarith
  have scale : 15 * θ ≤ 0.001 * (8 * m - 6 * θ) := by linarith
  have h : 15 * θ ^ 2 / (8 * m - 6 * θ) ≤ 0.001 * θ := by
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_right scale positive]
  linarith

/-- The calibrated unit-frequency relaxation contribution, after all
radial species energies are matched to the nonthermal launch. -/
theorem exterior_rate {U gain slope : ℝ}
    (fast : 3 * (1000 / 1001) * 480652 ≤ U)
    (matchEnergy : U ≤ 1.501 * gain)
    (source : slope = gain - 480652.9902) : 479050 < slope := by linarith

/-- An upper bound on conditional daughter energy survives weighting by
any positive distribution of the accepted reaction pairs. -/
theorem conditional_trace_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (halfTrace meanEnergy : X → ℝ)
    (ht : Integrable halfTrace μ) (he : Integrable meanEnergy μ)
    (daughter : ∀ᵐ x ∂μ, halfTrace x ≤ meanEnergy x)
    (boost : ∀ᵐ x ∂μ, meanEnergy x ≤ 4110) :
    (∫ x, halfTrace x ∂μ) ≤ ∫ _ : X, (4110 : ℝ) ∂μ :=
  (integral_mono_ae ht he daughter).trans (integral_mono_ae he (integrable_const _) boost)

/-- The accepted two-temperature thermal rate here is the total initial
15 keV microscopic average; b counts events per initial hot pair per second. -/
theorem core_rate {b halfTrace slope : ℝ} (positive : 0 ≤ b)
    (rate : b ≤ 0.005 * 2.871108) (perEvent : halfTrace ≤ 4110)
    (source : slope = (2 / 3) * 5e19 * 1.602176634e-16 * b * halfTrace) :
    slope < 315102 := by
  have h := mul_le_mul_of_nonneg_left perEvent positive
  linarith

/-- A scalar edge relaxation frequency that matched the hot initial
slope would have to be below the specified threshold. -/
theorem rate_necessary {ν unit hot : ℝ} (nonnegative : 0 ≤ ν)
    (edge : 479050 ≤ unit) (core : hot < 315102) (same : ν * unit = hot) :
    ν < 0.658 := by
  have h := mul_le_mul_of_nonneg_left edge nonnegative
  linarith

/-- A linear weak Faraday pairing has zero initial slope. A quadratic
stress bounded by time times a vanishing local current-energy budget has
the same property, without a spatial derivative of the magnetic field. -/
theorem weak_magnetic_tangent (linear quadratic budget : ℝ → ℝ)
    (faraday : Tendsto (fun t => linear t / t) (𝓝[>] 0) (𝓝 0))
    (shrinks : Tendsto budget (𝓝[>] 0) (𝓝 0))
    (energy : ∀ᶠ t in 𝓝[>] (0 : ℝ), |quadratic t| ≤ t * budget t) :
    Tendsto (fun t => (linear t + quadratic t) / t) (𝓝[>] 0) (𝓝 0) := by
  have hnorm : Tendsto (fun t => |quadratic t / t|) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ shrinks
    filter_upwards [energy, self_mem_nhdsWithin] with t ht hpos
    have hp : 0 < t := hpos
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using ht)
  have hq : Tendsto (fun t => quadratic t / t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hnorm
  simpa only [add_div, zero_add] using faraday.add hq

/-- An interior pressure probe cannot be balanced on a sequence of
regular positive slices approaching the initial instant. -/
theorem interior_force_gap (edge hot magnetic : ℝ → ℝ) {a b : ℝ}
    (edgeLimit : Tendsto (fun t => edge t / t) (𝓝[>] 0) (𝓝 a))
    (hotLimit : Tendsto (fun t => hot t / t) (𝓝[>] 0) (𝓝 b))
    (magneticLimit : Tendsto (fun t => magnetic t / t) (𝓝[>] 0) (𝓝 0))
    (ha : 479050 < a) (hb : b < 315102) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 163900 * t < edge t - hot t + magnetic t := by
  have lim := (edgeLimit.sub hotLimit).add magneticLimit
  have h : (163900 : ℝ) < a - b + 0 := by linarith
  filter_upwards [lim (Ioi_mem_nhds h), self_mem_nhdsWithin] with t ht hp
  have pos : 0 < t := hp
  change 163900 < edge t / t - hot t / t + magnetic t / t at ht
  rw [← sub_div, ← add_div] at ht
  exact (lt_div_iff₀ pos).mp ht

end PlasmaLean.Design.InitialPressureSplit
