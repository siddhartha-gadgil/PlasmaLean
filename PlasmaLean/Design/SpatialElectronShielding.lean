/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # Repeated gross incidence prices relaxation in an actual material skin -/

public section
noncomputable section
namespace PlasmaLean.Design.SpatialElectronShielding

open MeasureTheory Set

/-- A bounded subdose may be retained even if the remaining physical optical
depth is arbitrarily large. The chord is uniform over all time profiles. -/
theorem clipped_gain {A d L : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (cap : d ≤ L) (actual : d ≤ A) :
    d / L * (1 - Real.exp (-L)) ≤ 1 - Real.exp (-A) := by
  have hw : 0 ≤ d / L := div_nonneg hd hL.le
  have hw' : d / L ≤ 1 := (div_le_one hL).mpr cap
  have chord := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-L))
    (sub_nonneg.mpr hw') hw (show 1 - d / L + d / L = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at chord
  rw [show d / L * -L = -d by field_simp] at chord
  linarith only [chord, Real.exp_le_exp.mpr (neg_le_neg actual)]

/-- Over a half second, the chord for a rate clipped at one per second
retains at least 78 percent of the clipped dose. -/
theorem half_second_gain {A d : ℝ} (hd : 0 ≤ d) (cap : d ≤ 0.5) (actual : d ≤ A) :
    0.78 * d ≤ 1 - Real.exp (-A) := by
  have series := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have bound : Real.exp (-(1 / 2 : ℝ)) ≤ 0.61 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [series]
  have chord := clipped_gain (by norm_num : (0 : ℝ) < 1/2) hd (by linarith only [cap]) actual
  nlinarith only [chord, mul_le_mul_of_nonneg_right bound hd]

/-- After the crossing change of variables, every selected source phase
point contributes once for each qualifying future visit. -/
theorem visits_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {visits weight : X → ℝ} {m : ℝ}
    (hw : 0 ≤ᵐ[μ] weight) (hm : ∀ᵐ x ∂μ, m ≤ visits x)
    (hi : Integrable weight μ) (hp : Integrable (fun x => visits x * weight x) μ) :
    m * (∫ x, weight x ∂μ) ≤ ∫ x, visits x * weight x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul m) hp
  filter_upwards [hw, hm] with x hx hy
  exact mul_le_mul_of_nonneg_right hy hx

/-- First arrival and a uniform gap yield this many returns in the available
half second. All displayed times use physical seconds. -/
theorem finite_visits :
    (0.35e-12 : ℝ) + 62000000000 * 8e-12 < 0.5 := by norm_num

/-- The positive gain is counted with the actual tube volume per unit area,
the oriented cone fraction and the earlier one-second space-time average. -/
theorem skin_rate {dose fluence : ℝ}
    (ledger : 0.78 * 62000000000 * 970 * (0.99 * 0.5e-6) * dose ≤ fluence)
    (budget : fluence ≤ 900) : dose < 0.000039 := by linarith

/-- A clipped relaxation source and the positive part of inward supply must
dominate a bounded physical pressure slope. The second case allows huge rates. -/
theorem supply_pointwise {rate slope supply : ℝ} (cap : slope ≤ 955137)
    (ledger : slope ≤ 955137 * rate + supply) :
    slope ≤ 955137 * min rate 1 + max supply 0 := by
  by_cases h : rate ≤ 1
  · rw [min_eq_left h]
    linarith only [ledger, le_max_left supply 0]
  · rw [min_eq_right (le_of_not_ge h)]
    linarith only [cap, le_max_right supply 0]

/-- Integrated positive supply with the true first-second rise; the negative
part of supply can vary arbitrarily in space and time. -/
theorem supply_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {rate slope supply : X → ℝ}
    (hc : ∀ᵐ x ∂μ, slope x ≤ 955137)
    (law : ∀ᵐ x ∂μ, slope x ≤ 955137 * rate x + supply x)
    (hi : Integrable slope μ) (hr : Integrable (fun x => min (rate x) 1) μ)
    (hs : Integrable (fun x => max (supply x) 0) μ)
    (rise : 105470 < ∫ x, slope x ∂μ)
    (heat : (∫ x, min (rate x) 1 ∂μ) < 0.000039) :
    105432 < ∫ x, max (supply x) 0 ∂μ := by
  have bound := integral_mono_ae hi ((hr.const_mul 955137).add hs) (by
    filter_upwards [hc, law] with x hx hy
    exact supply_pointwise hx hy)
  change (∫ x, slope x ∂μ) ≤ ∫ x, 955137 * min (rate x) 1 + max (supply x) 0 ∂μ at bound
  rw [integral_add (hr.const_mul 955137) hs, integral_const_mul] at bound
  linarith

/-- A patch receiving at most 6000 Pa/s of signed inward supply spends a
fixed minimum clipped dose even when the true rate is unbounded. -/
theorem low_supply_rate {slope rate supply : ℝ} (heating : 12000 < slope)
    (low : supply ≤ 6000) (law : slope ≤ 955137 * rate + supply) :
    0.00627 ≤ min rate 1 := by
  exact le_min (by linarith) (by norm_num)

theorem low_supply_fraction {fraction dose : ℝ}
    (markov : 0.00627 * fraction ≤ dose) (heat : dose < 0.000039) :
    fraction < 0.00623 := by linarith

/-- The physical core pressure increment and the ceiling on its instantaneous
slope use different measurements. The second uses the maximum mean alpha
birth energy and the maximum rate, before any parent-loss debit. -/
theorem core_window :
    (105470 : ℝ) < (2/3) * (5e19 * 1.602176634e-16) * (19.35 + 0.4) ∧
    (2/3 : ℝ) * 4110 * 0.0341 * (5e19 * 1.602176634e-16) < 955137 := by
  norm_num

/-- If the inner cut delivers no net supply, high-rate events must cover
little volume but carry a large integrated excess. -/
theorem concentrated_rate {raw clipped excess fraction : ℝ}
    (noSupply : (105470 : ℝ) < 955137 * raw)
    (heat : clipped < 0.000039) (split : raw = clipped + excess)
    (area : fraction ≤ clipped) :
    fraction < 0.000039 ∧ 2800 * fraction < excess := by
  constructor <;> linarith

theorem capped_net_supply {supply rateMean : ℝ}
    (rise : 105470 < 955137 * rateMean + supply)
    (rateCap : rateMean ≤ 1000 * 0.000039) : 68219 < supply := by linarith

/-- Higher clipping ceilings improve the net-supply test for bounded
rates. Here L is the ceiling times the half-second visit window. -/
theorem large_dose_gain {A d L : ℝ} (large : 500 ≤ L) (hd : 0 ≤ d)
    (cap : d ≤ L) (actual : d ≤ A) : (0.999 / L) * d ≤ 1 - Real.exp (-A) := by
  have hL : 0 < L := by linarith
  have series := Real.sum_le_exp_of_nonneg (x := (500 : ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  have tiny : Real.exp (-L) ≤ 0.001 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [series, Real.exp_le_exp.mpr large]
  have cmp := mul_le_mul_of_nonneg_left (show (0.999 : ℝ) ≤ 1 - Real.exp (-L) by linarith)
    (div_nonneg hd hL.le)
  calc
    0.999 / L * d = d / L * 0.999 := by ring
    _ ≤ _ := cmp.trans (clipped_gain hL hd cap actual)

/-- Direct use of the higher ceiling, instead of extrapolating the
unit-clipped bound, prices the signed cut flux at 1000 and 7290 /s. -/
theorem bounded_rate_supply {supply raw L : ℝ}
    (rise : 105470 < 955137 * raw + supply)
    (heat : 0.999 * 29769300 * raw ≤ 900 * L) :
    (L ≤ 500 → 91017 < supply) ∧ (L ≤ 3645 → 111 < supply) := by
  constructor <;> intro bound <;> linarith

end PlasmaLean.Design.SpatialElectronShielding
