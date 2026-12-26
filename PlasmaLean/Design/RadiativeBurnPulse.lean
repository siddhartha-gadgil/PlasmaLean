/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CoupledCollisionalBurn
import Mathlib.Tactic

/-! # Radiation during the four-percent homogeneous burn

The charged system uses the specified Kramers electron–ion continuous slowing
law. The separate photon statement concerns first Compton scattering on a
measured column of isotropic electrons, not absorption or electrical output.
-/

public section
namespace PlasmaLean.Design.RadiativeBurnPulse

/-- The Jüttner speed integral, after division by its nonrelativistic
Maxwell mean, has numerator `1 + a` and thermal normalization `Z`. -/
theorem thermal_speed_ratio {a Z : ℝ} (ha : 0 ≤ a) (hz : 1 + 1.5 * a ≤ Z) :
    (1 + a) / Z ≤ 1 := by
  apply (div_le_iff₀ (by linarith : 0 < Z)).mpr
  linarith

/-- In SI units the NRL thermal coefficient and the charged-particle
inventories imply an energy loss below 4.7 keV per initial pair per second
at unit multiplier, up to a matched temperature of 44 keV. -/
theorem kramers_loss_cap {b θ loss : ℝ} (hb : b ≤ 0.04) (hz : 0 ≤ 1 + b)
    (hθ : θ ≤ 44)
    (hl : loss * (5e19 * 1.602176634e-16) ≤
      1.69e-38 * 1e20 * (1e20 * (1 + b)) * Real.sqrt (1000 * θ)) : loss < 4.7 := by
  have hroot : Real.sqrt (1000 * θ) ≤ 210 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> linarith only [hθ]
  have bounds := mul_le_mul hroot (show 1 + b ≤ 1.04 by linarith) hz (by norm_num)
  linarith only [bounds, hl]

/-- The rate-envelope proof gives positive net charged-energy production
even with twice the nominal cooling law. This strict margin closes the
lower-temperature bootstrap in the kinetic evolution. -/
theorem energy_growth {b db heat loss : ℝ} (hb : b ≤ 0.04)
    (hr : 0.005 * (1.749 - 20 * b) ≤ db) (hf : 3020 * db ≤ heat)
    (hl : loss ≤ 9.4) : 4.9 < heat - loss := by
  linarith only [hb, hr, hf, hl]

/-- If the electron refresh frequency is at least one inverse second, the
actual half-trace stays above the invariant lower barrier of 35.6 keV per
initial pair. The radiation drains no more half-trace than kinetic energy. -/
theorem electron_barrier {ν q dq target sink : ℝ} (hν : 1 ≤ ν)
    (ht : 45 ≤ target) (hs : sink ≤ 9.4) (hd : dq = ν * (target - q) - sink) :
    0 ≤ dq + ν * (q - 35.6) := by
  linarith only [hd, hs, mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ ν), hν]

/-- Total charged pressure at the burn gate, allowing emitted photon energy
to leave the charged particles and allowing the alphas to thermalize. -/
theorem radiating_gate_pressure {U loss defect pressure : ℝ}
    (henergy : 210.8 - loss ≤ U) (hd : defect ≤ 16)
    (hp : pressure = (5e19 * 1.602176634e-16) * (2 / 3) * (U - defect)) :
    (loss ≤ 6.2 * 4.7 → 884000 < pressure) ∧
      (loss ≤ 6.2 * 9.4 → 729000 < pressure) := by
  constructor <;> intro h <;> linarith only [h, henergy, hd, hp]

/-- The differential Klein–Nishina bracket dominates the Thomson bracket
times the squared rest-frame photon energy ratio. -/
theorem klein_nishina_bracket {r angular : ℝ} (hr : 0 < r) :
    r ^ 2 * (2 - angular) ≤ r ^ 2 * (r + 1 / r - angular) := by
  have h : 2 ≤ r + 1 / r := by
    have hs := sq_nonneg (r - 1)
    field_simp [hr.ne']
    linarith only [hs]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)

/-- A laboratory photon up to 100 keV and an electron of at most 200 keV
kinetic energy have a Compton cross section above 26% of the Thomson one
using the stated upper boost and a 510 keV rest-mass lower bound. -/
theorem soft_photon_cross_section {x ratio : ℝ} (hx : 0 ≤ x) (hb : x ≤ 2.4 * 100 / 510)
    (hbound : 1 / (1 + 2 * x) ^ 2 ≤ ratio) : 0.26 < ratio := by
  have hx' := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 2 * x)
    (show 1 + 2 * x ≤ 1 + 2 * (2.4 * 100 / 510) by linarith) 2
  apply lt_of_lt_of_le _ hbound
  apply (lt_div_iff₀ (sq_pos_of_pos (by linarith))).mpr
  linarith only [hx']

/-- A Markov tail estimate and isotropic incident-flux normalization give
this lower opacity regardless of the electron distribution above 200 keV. -/
theorem scattering_opacity {slow ratio : ℝ} (hkin : 200 * (1 - slow) ≤ 73.62)
    (hangle : 0.26 * slow ≤ ratio) : 0.16 < ratio := by
  linarith only [hkin, hangle]

/-- The no-first-scatter transmission of an independent photon across a
6.2 light-second electron column is below fifteen percent. -/
theorem unscattered_column {depth : ℝ}
    (hd : 0.16 * 1e20 * 6.65e-29 * 299792458 * 6.2 ≤ depth) :
    Real.exp (-depth) < 0.15 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.96) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hmono := Real.exp_le_exp.mpr (show 1.96 ≤ depth by linarith only [hd])
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith only [he, hmono]

end PlasmaLean.Design.RadiativeBurnPulse
