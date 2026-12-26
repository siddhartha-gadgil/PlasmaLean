/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Pressure or charged-energy export at finite burn fractions

The final kinetic stress trace bounds the full relativistic kinetic energy.
The two burn gates use keV per nominal initial pair in the marked volume.
The neutron-credit cycle uses MeV per event in a common reaction population.
-/

public section
namespace PlasmaLean.Design.FiniteBurnAshPressure

/-- In MeV with c=1, the center-of-mass mass shell gives an angle-independent
lower bound on the alpha kinetic energy in that frame. -/
theorem alpha_cm_energy {m p k : ℝ} (hm : m ≤ 3728) (hp : 162 ≤ p)
    (hk : 0 ≤ k) (hshell : p ^ 2 = k * (2 * m + k)) : 3.515 < k := by
  by_contra! h
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 162) hp 2
  have hu := mul_le_mul_of_nonneg_left
    (show 2 * m + k ≤ 2 * 3728 + 3.515 by linarith) hk
  linarith only [hshell, hsq, hu, h]

/-- Zero conditional CM dipole cancels the linear boost term for each
incident pair. Energy conservation relates the two mean product yields. -/
theorem mean_yields {m kCM boost kLab fuel neutron q : ℝ}
    (hm : 0 ≤ m) (hk : 3.515 < kCM) (hb : 1 ≤ boost)
    (hmean : kLab + m = boost * (m + kCM)) (hf : fuel ≤ 0.12)
    (hy : q ≤ 17.590) (hen : kLab + neutron = q + fuel) :
    3.39 < kLab - fuel ∧ neutron < 14.199 := by
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ m + kCM by linarith)
  constructor <;> linarith only [hmean, h, hf, hk, hy, hen]

/-- The counted kinetic energy and one-percent radial liner gap bound
the net charged energy exported. The initial hot fraction refers to
geometric marked volume, and P to uniform plateau pressure per pair. -/
theorem gate_balance {P VfPV A fraction q b : ℝ} (hP : 0 ≤ P)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hf : 0.95 ≤ fraction)
    (hbalance : fraction * (1.5 * P + q * b) ≤ 3 * VfPV + A)
    (hliner : 0.999 ^ 2 * VfPV ≤ 1.011 ^ 2 * P) :
    0.95 * (1.5 * P + q * b) ≤ 3 * ((1.011 / 0.999) ^ 2 * P) + A := by
  have h := mul_le_mul_of_nonneg_right hf (show 0 ≤ 1.5 * P + q * b by positivity)
  linarith only [h, hbalance, hliner]

/-- With the angularly unrestricted lower yield of 2.33 MeV, the narrow
three-percent gate requires positive export, even with an unbounded tail. -/
theorem narrow_export {P A : ℝ} (hp : P ≤ 40.3)
    (h : 0.95 * (1.5 * P + 2330 * 0.03) ≤ 3 * ((1.011 / 0.999) ^ 2 * P) + A) :
    0.0105 < A := by
  linarith only [hp, h]

/-- The four-percent gate for the broad 15 keV momentum preparation gives
the following floor in keV per nominal pair. -/
theorem broad_export {P A : ℝ} (hp : P ≤ 50)
    (h : 0.95 * (1.5 * P + 2330 * 0.04) ≤ 3 * ((1.011 / 0.999) ^ 2 * P) + A) :
    6.16 < A := by
  linarith only [hp, h]

/-- Zero conditional CM dipole gives a larger export floor, in keV per
nominal pair, separately for each preparation and its burn fraction. -/
theorem mean_yield_exports {P₁ P₂ A₁ A₂ : ℝ} (hn : P₁ ≤ 40.3) (hb : P₂ ≤ 50)
    (h₁ : 0.95 * (1.5 * P₁ + 3390 * 0.03) ≤ 3 * ((1.011 / 0.999) ^ 2 * P₁) + A₁)
    (h₂ : 0.95 * (1.5 * P₂ + 3390 * 0.04) ≤ 3 * ((1.011 / 0.999) ^ 2 * P₂) + A₂) :
    30.2 < A₁ ∧ 46.4 < A₂ := by
  constructor <;> linarith only [hn, hb, h₁, h₂]

/-- A positive cycle financed by neutron energy alone must provide
pressure headroom or charged-energy export, independent of the tail and
stopping time. The entire initial thermal stock is billed. -/
theorem neutron_only_pressure_or_exhaust {P₀ P U₀ U A Y : ℝ} (hp : 0 < P₀)
    (hstart : 1.5 * P₀ ≤ U₀) (hcycle : U₀ < 0.2 * 14.199 * Y)
    (henergy : U₀ + 3.39 * Y ≤ U + A) (htrace : U ≤ 3 * P) :
    3.29 * P₀ < 3 * P + A := by
  linarith only [hp, hstart, hcycle, henergy, htrace]

/-- If the initial mean pressure caps the expanded plasma in a liner
with a one-percent radial gap, neutron-only positive gain forces
export above 21 percent of the initial pressure integral. -/
theorem neutron_only_liner_exhaust {P₀ P A : ℝ} (hp : 0 < P₀)
    (hliner : 0.999 ^ 2 * P ≤ 1.011 ^ 2 * P₀) (h : 3.29 * P₀ < 3 * P + A) :
    0.21 * P₀ < A := by
  linarith only [hp, hliner, h]

end PlasmaLean.Design.FiniteBurnAshPressure
