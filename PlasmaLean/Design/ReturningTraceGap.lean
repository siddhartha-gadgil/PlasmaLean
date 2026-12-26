/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.VariableTargetRefill
import Mathlib.Tactic

/-! # Return of a shrinking electron population to a specular wall

An open unoccupied interval of incident energies observes positive thermal
production in the nearby gas. A different interval tests survival of the
initial population on short returning magnetic flights.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ReturningTraceGap

open Set MeasureTheory Filter

/-- Positivity of a detected thermal band forces vanishing refresh rate almost
everywhere on its visible space-time region when the material records no events. -/
theorem no_refresh_of_empty_band {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (rate visibility : X → ℝ) (positive : 0 ≤ᵐ[μ] rate)
    (visible : ∀ᵐ x ∂μ, 0 < visibility x)
    (finite : Integrable (fun x => rate x * visibility x) μ)
    (empty : (∫ x, rate x * visibility x ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ, rate x = 0 := by
  have nn : ∀ᵐ x ∂μ, 0 ≤ rate x * visibility x := by
    filter_upwards [positive, visible] with x hx hv
    exact mul_nonneg hx hv.le
  have zero := (integral_eq_zero_iff_of_nonneg_ae nn finite).mp
    (le_antisymm empty (integral_nonneg_of_ae nn))
  filter_upwards [zero, visible] with x hx hv
  exact (mul_eq_zero.mp hx).resolve_right hv.ne'

/-- A continuous signed distance that starts by increasing and later reaches
its quadratic upper barrier must have a positive first-return candidate. -/
theorem positive_return {d : ℝ → ℝ} {s t speed bend : ℝ}
    (times : s ∈ Ioo 0 t) (inside : 0 < d s) (continuous : ContinuousOn d (Icc s t))
    (curve : d t ≤ speed * t - bend * t ^ 2 / 2)
    (deadline : 2 * speed ≤ bend * t) : ∃ u ∈ Ioc 0 t, d u = 0 := by
  have p := mul_le_mul_of_nonneg_right deadline (le_of_lt (times.1.trans times.2))
  have edge : d t ≤ 0 := by nlinarith only [curve, p]
  obtain ⟨u, hu, eq⟩ := intermediate_value_Icc' times.2.le continuous
    (show (0 : ℝ) ∈ Icc (d t) (d s) from ⟨edge, inside.le⟩)
  exact ⟨u, ⟨lt_of_lt_of_le times.1 hu.1, hu.2⟩, eq⟩

/-- The maximum on a fixed momentum sphere is paid for by attenuation
on each returning path departing from a maximizing direction. -/
theorem return_price {start finish κ A : ℝ} (amplitude : 0 ≤ 1 - κ * start)
    (trace : Real.exp (-A) * (1 - κ * start) ≤ 1 - κ * finish) :
    κ * (finish - start) ≤ A * (1 - κ * start) := by
  have bound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-A)) amplitude
  linarith only [bound, trace]

/-- On a loss-free returning arc a decaying maximum is incompatible with
the boundary values, independently of the interior distribution. -/
theorem no_lossless_return {start finish κ A : ℝ} (positive : 0 < κ)
    (increase : start < finish) (amplitude : 0 ≤ 1 - κ * start)
    (noLoss : A = 0)
    (survive : Real.exp (-A) * (1 - κ * start) ≤ 1 - κ * finish) : False := by
  have price := return_price amplitude survive
  rw [noLoss, zero_mul] at price
  exact (not_lt_of_ge price) (mul_pos positive (sub_pos.mpr increase))

/-- At grazing, equal values of a changing shell at two radii would require
the same thermal target at both radii. A finite-temperature Jüttner law on a
ray perpendicular to its tilt is strictly decreasing in kinetic energy. -/
theorem no_equal_grazing_levels {ν value slope target₁ target₂ : ℝ}
    (distinct : target₂ < target₁) (changing : slope ≠ 0)
    (lower : slope = ν * (target₁ - value))
    (upper : slope = ν * (target₂ - value)) : False := by
  have zero : ν * (target₁ - target₂) = 0 := by linarith only [lower, upper]
  have stopped := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr distinct.ne')
  rw [stopped, zero_mul] at lower
  exact changing lower

/-- The price per unit time survives passage to arbitrarily shallow
returns when the average hazard converges to its boundary value. -/
theorem wall_rate {ds rate : ℕ → ℝ} {κ w slope boundary : ℝ}
    (slopeLimit : Tendsto ds atTop (nhds slope))
    (rateLimit : Tendsto rate atTop (nhds boundary))
    (returns : ∀ i, κ * ds i ≤ rate i * (1 - κ * w)) :
    κ * slope ≤ boundary * (1 - κ * w) := by
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul slopeLimit)
    (rateLimit.mul_const _) (Eventually.of_forall returns)

/-- The measured initial pressure ramp and the high-shell coefficient price
the rate even if the interior imports the entire pressure moment. -/
theorem nominal_rate {κ slope w rate : ℝ} (shell : 0.98 ≤ κ)
    (ramp : 12000 / 476000 ≤ slope) (positive : 0 ≤ rate)
    (fraction : 0 ≤ κ * w) (trace : κ * slope ≤ rate * (1 - κ * w)) :
    0.0246 < rate := by
  have lower := mul_le_mul shell ramp (by norm_num) (by linarith)
  linarith only [trace, lower, mul_nonneg positive fraction]

/-- With the stated spatial rate tolerance, the measured positive 20–160 eV
common population yields an excessive wall readout even at finite flight time. -/
theorem collar_heat {rate wallRate q : ℝ} (boundary : 0.0246 < wallRate)
    (variation : wallRate - 20 * 0.0005 ≤ rate)
    (readout : 0.999 * 20 * rate * 11850 / 4 ≤ q) : 860 < q := by linarith

/-- The actual operating predicate includes the pointwise material ceiling. -/
theorem no_pulse_of_collar_heat {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration}
    {t rate wallRate : ℝ} (time : t ∈ Icc 0 s.duration)
    (cap : (s.wallFluxLimit : ℝ) ≤ 600) (boundary : 0.0246 < wallRate)
    (variation : wallRate - 20 * 0.0005 ≤ rate)
    (readout : 0.999 * 20 * rate * 11850 / 4 ≤ h.wallHeatFlux t) :
    ¬ Contract.FinitePulsePerformance s h := by
  intro met
  have upper := (met.maintained.2.wall t time).2.2.trans cap
  linarith [collar_heat boundary variation readout]

end PlasmaLean.Design.ReturningTraceGap
