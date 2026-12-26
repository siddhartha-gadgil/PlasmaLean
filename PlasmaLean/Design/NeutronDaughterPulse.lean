/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallNeutronDecay
public import PlasmaLean.Design.FiniteBurnAshPressure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Free neutron beta daughters at the first narrow-shell burn gate

Time is in seconds, individual product energies in MeV, and the pressure
and startup ledgers in keV per specified initial pair. Population bounds
describe continuum transport or expectations in the stated reaction model.
-/

public section
namespace PlasmaLean.Design.NeutronDaughterPulse

open MeasureTheory

/-- The neutrino boost and the three-body energy ledger leave almost the
entire incoming neutron kinetic energy with the charged daughters. -/
theorem daughter_energy {mass K momentum Q neutrino daughters : ℝ}
    (hm : 939 ≤ mass) (hK : K ≤ 15.6) (hk : 12 ≤ K) (hp : momentum ≤ 171)
    (hq : 0.782 ≤ Q) (hq' : Q ≤ 0.783) (hn : 0 ≤ neutrino)
    (hboost : neutrino ≤ ((mass + K + momentum) / mass) * 0.783)
    (he : daughters = K + Q - neutrino) :
    neutrino < 0.94 ∧ 11.84 < daughters ∧ daughters ≤ 16.383 := by
  have hz : (mass + K + momentum) / mass < 1.20 := by
    apply (div_lt_iff₀ (show 0 < mass by linarith)).2
    linarith
  constructor <;> [skip; constructor] <;> linarith

/-- Nonnegative neutron kinetic energy and the observed rest lifetime put
the lab lifetime between 850 and 916 seconds for this spectrum. -/
theorem lab_lifetime {mass K τ L : ℝ} (hm : 939 ≤ mass) (hk : 0 ≤ K)
    (hK : K ≤ 15.6) (hτ : 850 ≤ τ) (hu : τ ≤ 900)
    (hL : L = (1 + K / mass) * τ) : 850 ≤ L ∧ L < 916 := by
  have hm' : 0 < mass := by linarith
  have h : K / mass ≤ 15.6 / 939 := by
    apply (div_le_iff₀ hm').mpr
    linarith
  have hτ' : 0 ≤ τ := by linarith
  rw [hL]
  have lo := mul_nonneg (div_nonneg hk hm'.le) hτ'
  have hi := mul_le_mul_of_nonneg_right (show 1 + K / mass ≤ 1 + 15.6 / 939 by linarith) hτ'
  constructor <;> linarith

/-- No single neutron batch can decay by as much as 1.9 percent during
the declared sixteen-second pulse under the conservative lifetime floor. -/
theorem prompt_fraction_cap {age L : ℝ} (ha : age ≤ 16) (hl : 850 ≤ L) :
    1 - Real.exp (-(age / L)) < 0.019 := by
  have hu : age / L ≤ 16 / 850 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith only [hu, Real.one_sub_le_exp_neg (age / L)]

/-- A normalized birth of age `x*T` has at least this decay probability
at a gate that takes at least 9.12 seconds. This is uniform over its energy. -/
theorem decay_probability_floor {x T L : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 9.12 ≤ T) (hl : 0 < L) (hu : L ≤ 916) :
    0.0099 * x ≤ 1 - Real.exp (-(x * T / L)) := by
  let a : ℝ := 9.12 / 916
  have hlow : a * x ≤ x * T / L := by
    apply (le_div_iff₀ hl).mpr
    dsimp only [a]
    nlinarith only [mul_nonneg hx (show 0 ≤ T - (9.12 / 916) * L by linarith)]
  have hax : 0 ≤ a * x := by dsimp only [a]; positivity
  have hlin : 0 ≤ 1 - 0.0099 * x := by linarith
  have pol := Real.quadratic_le_exp_of_nonneg hax
  have hp := mul_le_mul_of_nonneg_left pol hlin
  have hx2 := mul_nonneg hx (sub_nonneg.mpr hx')
  have hx3 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')
  have hwide := Real.exp_le_exp.mpr hlow
  have hwide' := mul_le_mul_of_nonneg_left hwide hlin
  rw [Real.exp_neg, ← one_div]
  have hfinal : 1 / Real.exp (x * T / L) ≤ 1 - 0.0099 * x := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    dsimp only [a] at hp hwide'
    nlinarith only [hp, hwide', hx2, hx3, hx]
  linarith

/-- In normalized age coordinates a declining fusion birth rate is a
nondecreasing density. It gives mean age at least one half, with the
birth rate itself as the weight. -/
theorem birth_age_mean (r : ℝ → ℝ) (hc : Continuous r)
    (hm : MonotoneOn r (Set.Icc 0 1)) :
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, r x) ≤ ∫ x in (0 : ℝ)..1, x * r x := by
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
      x * r (1 / 2) + (1 / 2) * r x ≤ x * r x + (1 / 2) * r (1 / 2) := by
    rcases le_total x (1 / 2) with he | he
    · nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hm hx half he))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hm half hx he))]
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (μ := volume)
    (((continuous_id.mul continuous_const).add (continuous_const.mul hc)).intervalIntegrable 0 1)
    (((continuous_id.mul hc).add continuous_const).intervalIntegrable 0 1) hpoint
  simp only [Pi.add_apply, Pi.mul_apply, id_eq] at h
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_id, intervalIntegral.integral_const] at h
  · simp only [sub_zero, one_smul, one_pow, zero_pow (by norm_num : 2 ≠ 0)] at h
    linarith only [h]
  all_goals first | exact (continuous_id.mul continuous_const).intervalIntegrable ..
                  | exact (continuous_const.mul hc).intervalIntegrable ..
                  | exact (continuous_id.mul hc).intervalIntegrable ..
                  | exact continuous_const.intervalIntegrable ..

/-- Integrate a uniform batch probability floor against the actual birth
profile, using the age bound proved above. `d` is the density of decays
by the gate indexed by normalized birth age. -/
theorem gate_decay_count (r d : ℝ → ℝ) (hr : Continuous r) (hd : Continuous d)
    (hm : MonotoneOn r (Set.Icc 0 1))
    (hpoint : ∀ x ∈ Set.Icc 0 1, 0.0099 * (x * r x) ≤ d x) :
    0.00495 * (∫ x in (0 : ℝ)..1, r x) ≤ ∫ x in (0 : ℝ)..1, d x := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (μ := volume)
    ((continuous_const.mul (continuous_id.mul hr)).intervalIntegrable 0 1)
    (hd.intervalIntegrable 0 1) hpoint
  simp only [Pi.mul_apply, id_eq] at h
  rw [intervalIntegral.integral_const_mul] at h
  linarith only [birth_age_mean r hr hm, h]

/-- Charged-energy export for the narrow first-passage gate, with an
actual lower bound on alpha addition and another on decayed neutrons. -/
theorem gate_exhaust {P A q d : ℝ} (hP : P ≤ 40.3) (hd : 0.00495 ≤ d)
    (h : 0.95 * (1.5 * P + 0.03 * (q + 11840 * d)) ≤
      3 * ((1.011 / 0.999) ^ 2 * P) + A) :
    (2330 ≤ q → 1.68 < A) ∧ (3390 ≤ q → 31.87 < A) := by
  constructor <;> intro hq <;> linarith only [h, hd, hP, hq]

/-- Gross charged energy only, before any heat-to-electric losses. All
alphas are credited. Only already decayed neutrons can supply daughters. -/
theorem prompt_deep_credit {alpha decayed heat : ℝ} (ha : alpha ≤ 5.71)
    (hd : decayed ≤ 0.019) (h : heat ≤ alpha + decayed * 16.383) : heat < 6.03 := by
  linarith

/-- The whole startup fails to break even by the gate under the specified
full-device event counts. Every edge event is granted even the beta Q. -/
theorem prompt_cycle_excluded {edge heat efficiency startup : ℝ}
    (he : edge ≤ 0.0064) (hh : heat ≤ 0.03 * 6.03 + edge * 18.50)
    (hn : 0 ≤ heat) (hη : efficiency ≤ 0.20) (hs : 60 ≤ startup) :
    1000 * (efficiency * heat) < startup := by
  linarith only [mul_le_mul_of_nonneg_right hη hn, hh, he, hs]

end PlasmaLean.Design.NeutronDaughterPulse
