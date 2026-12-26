/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CollisionalWallRefill

/-!
# Reaction and electron incidence for the repaired weak angular launch

The estimates use the charged kinetic-energy ledger, the spherical target
at 99 eV and the weighted trace comparison in a fixed magnetic guide.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ReactingWeakWallRefill

open Set MeasureTheory Contract

/-- Averaging a positive deposition over the actual event measure. The
quantities inside this lemma use MeV per reaction. -/
theorem event_deposition {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (ash fuels : X → ℝ) (ha : Integrable ash μ)
    (hf : Integrable fuels μ) (daughter : ∀ᵐ x ∂μ, 1.4 ≤ ash x)
    (incoming : ∀ᵐ x ∂μ, fuels x ≤ 0.4) :
    (∫ _ : X, (1 : ℝ) ∂μ) ≤ ∫ x, ash x - fuels x ∂μ := by
  apply integral_mono_ae (integrable_const _) (ha.sub hf)
  filter_upwards [daughter, incoming] with x hx hy
  change 1 ≤ ash x - fuels x
  linarith

/-- Fast shell kinetic energy divided by its raw trace contribution, with
the total and rest energies in common units. -/
theorem fast_energy_ratio {E m : ℝ} (hm : 0 < m) (fast : 1000 * m ≤ E) :
    (1000 / 1001 : ℝ) ≤ E / (E + m) := by
  apply (le_div_iff₀ (by linarith : 0 < E + m)).mpr
  linarith

/-- Temperature of the actual radial gain at every reference time. -/
theorem reacting_temperature {U P θ N : ℝ} (pressure : 480652 ≤ P)
    (energy : 3 * (1000 / 1001) * P ≤ U)
    (count : N ≤ 2 * 1.505e22) (warm : 0 ≤ θ)
    (target : U ≤ 3 * N * (θ * 1.602176634e-19)) : 99 < θ := by
  have h := mul_le_mul_of_nonneg_right count warm
  linarith

/-- A normalized increasing likelihood ratio raises the mean of every
observable with the same crossing sign. Applied to the two thermal
momentum densities with observable kinetic energy times speed. -/
theorem radial_flux_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (cool hot obs : X → ℝ) (pivot : ℝ)
    (hc : Integrable cool μ) (hh : Integrable hot μ)
    (oc : Integrable (fun x => obs x * cool x) μ)
    (oh : Integrable (fun x => obs x * hot x) μ)
    (normalized : ∫ x, cool x ∂μ = ∫ x, hot x ∂μ)
    (crossing : ∀ᵐ x ∂μ, 0 ≤ (obs x - pivot) * (hot x - cool x)) :
    (∫ x, obs x * cool x ∂μ) ≤ ∫ x, obs x * hot x ∂μ := by
  have bound := integral_mono_ae (oc.add (hh.const_mul pivot)) (oh.add (hc.const_mul pivot))
    (show ∀ᵐ x ∂μ, obs x * cool x + pivot * hot x ≤ obs x * hot x + pivot * cool x by
      filter_upwards [crossing] with x hx
      nlinarith only [hx])
  simp only [Pi.add_apply, integral_add oc (hh.const_mul pivot),
    integral_add oh (hc.const_mul pivot), integral_const_mul, normalized] at bound
  linarith

/-- The radial electron target at 99 eV. The upper bound on the ratio is
used only at this single comparison temperature. -/
theorem target_at_99 {y speed flux : ℝ} (ratio : 99 / 512000 ≤ y)
    (small : y ≤ 0.0002)
    (radial : 299792458 * Real.sqrt (2 * y / Real.pi) /
      (1 + 15 * y / 8 + 15 * y ^ 2 / 16) ≤ speed)
    (gross : 1.505e22 * (99 * 1.602176634e-19) * speed ≤ flux) : 7.8e11 < flux := by
  have ypos : 0 ≤ y := by linarith
  have hs : (0.01103 : ℝ) ≤ Real.sqrt (2 * y / Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_lt_d6, ratio]
  have yy : y ^ 2 ≤ 0.0002 ^ 2 := (sq_le_sq₀ ypos (by norm_num)).mpr small
  have den : 0 < 1 + 15 * y / 8 + 15 * y ^ 2 / 16 := by positivity
  have ub : 1 + 15 * y / 8 + 15 * y ^ 2 / 16 ≤ 1.001 := by linarith only [yy, small]
  have sp : 3.3e6 ≤ speed := le_trans (by
    apply (le_div_iff₀ den).mpr
    linarith only [hs, ub]) radial
  linarith

/-- The maximal pointwise pair response bounds fractional depletion at
one nanosecond even for arbitrary nonthermal parents. -/
theorem early_fuel_fraction {b : ℝ}
    (events : b ≤ 1e-9 * (18e-22) * (1.505e22 / 2) ^ 2) :
    b / (1.505e22 / 2) < 1.36e-8 := by linarith

/-- The regenerated electron flux violates the cap throughout the
remaining gate, even allowing a weighted trace discrepancy of 50 W/m². -/
theorem after_one_ns {t q : ℝ} (age : 1e-9 ≤ t)
    (trace : 7.8e11 * (1 - Real.exp (-t)) - 50 ≤ q) : 729 < q := by
  have a := CollisionalWallRefill.refill_fraction (a := 1e-9) (by norm_num)
  have b : Real.exp (-t) ≤ Real.exp (-1e-9) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Any measured offending regular time rules out the full operating
point, including when the kinetic trace was constructed almost everywhere. -/
theorem no_operating_pulse {V : NNReal} {history : PulseHistory 1.5} {t q : ℝ}
    (age : 1e-9 ≤ t) (stop : t ≤ 1.5)
    (trace : 7.8e11 * (1 - Real.exp (-t)) - 50 ≤ q)
    (material : q ≤ history.wallHeatFlux t) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  intro met
  have h := ((met.maintained.2.wall t ⟨by linarith, stop⟩).2).2
  change history.wallHeatFlux t ≤ 600 at h
  linarith only [after_one_ns age trace, material, h]

end PlasmaLean.Design.ReactingWeakWallRefill
