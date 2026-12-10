/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# Conduction current in a cold force-free mantle with common-rate BGK relaxation

The spatial projection tests the charge-weighted velocity moment against the
prescribed Ampère current. The physical integration-by-parts hypotheses and
the relative vector potential on a toroidal mantle are derived in N-309.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ColdMantleCurrent

open MeasureTheory Set

/-- The momentum integration by parts for a common Jüttner exponent is
β times the mean velocity component equals its linear momentum coefficient.
Multiplying by the particle counts gives zero net target current in a
locally neutral two-species mantle, for every common boost. -/
theorem neutral_target_component {β u vD ve qD qe nD ne : ℝ}
    (hβ : β ≠ 0) (d : β * vD = u) (e : β * ve = u)
    (neutral : qD * nD + qe * ne = 0) : qD * nD * vD + qe * ne * ve = 0 := by
  apply (mul_eq_zero.mp (show β * (qD * nD * vD + qe * ne * ve) = 0 by
    linear_combination qD * nD * d + qe * ne * e + u * neutral)).resolve_left hβ

/-- The Lorentz term in the velocity moment has zero parallel component.
The coefficient encompasses the speed-dependent inverse relativistic mass. -/
theorem magnetic_projection (bx by₁ bz vx vy vz a : ℝ) :
    bx * (a * (vy * bz - vz * by₁)) + by₁ * (a * (vz * bx - vx * bz)) +
      bz * (a * (vx * by₁ - vy * bx)) = 0 := by ring

variable {X : Type*} [MeasurableSpace X] {vol : Measure X}
variable {E : Type*} [NormedAddCommGroup E]

/-- The signed derivative of the Ampère-current pairing at an isotropic
charge-weighted velocity moment. The integral of the gradient term is zero
because the fixed test current is divergence free and tangent to both ends. -/
theorem projected_current_derivative (J : X → E) (rate pressureGradient : X → ℝ) {ν : ℝ}
    (hRate : Integrable rate vol) (hGrad : Integrable pressureGradient vol)
    (moment : ∀ᵐ x ∂vol, rate x + pressureGradient x = -ν * ‖J x‖ ^ 2)
    (weakGrad : ∫ x, pressureGradient x ∂vol = 0) :
    (∫ x, rate x ∂vol) = -ν * ∫ x, ‖J x‖ ^ 2 ∂vol := by
  have h := integral_congr_ae moment
  rw [integral_add hRate hGrad, weakGrad, add_zero, integral_const_mul] at h
  exact h

/-- A static Maxwell state at such a regular instant has zero current
almost everywhere, for every strictly positive common collision frequency. -/
theorem static_current_zero (J : X → E) {ν : ℝ} (positive : 0 < ν)
    (finite : Integrable (fun x => ‖J x‖ ^ 2) vol)
    (fixed : (-ν) * (∫ x, ‖J x‖ ^ 2 ∂vol) = 0) : ∀ᵐ x ∂vol, J x = 0 := by
  have hz := (mul_eq_zero.mp fixed).resolve_left (neg_ne_zero.mpr positive.ne')
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg ‖J x‖)) finite).mp hz
  filter_upwards [h] with x hx
  exact norm_eq_zero.mp (by simpa using hx)

/-- An anisotropic flux of charge-weighted velocity can supply a stationary
current only by its contraction with the current gradient or its tangential
boundary traction. Extra signed work permits independent drives. -/
theorem stress_traction_budget {Y : Type*} [MeasurableSpace Y] (area : Measure Y)
    (bulk : X → ℝ) (wall : Y → ℝ) {ν size work : ℝ}
    (balance : ν * size = (∫ x, bulk x ∂vol) - (∫ x, wall x ∂area) + work) :
    ν * size ≤ (∫ x, |bulk x| ∂vol) + (∫ x, |wall x| ∂area) + |work| := by
  have hb := (le_abs_self (∫ x, bulk x ∂vol)).trans (abs_integral_le_integral_abs (μ := vol))
  have ht := (neg_le_abs (∫ x, wall x ∂area)).trans (abs_integral_le_integral_abs (μ := area))
  linarith only [balance, hb, ht, le_abs_self work]

/-- Differentiated Ampère at a curl-matched, zero-electric-field launch
makes the relative-potential magnetic observable respond at third order. -/
theorem maxwell_magnetic_jet {ν size ε currentRate electricAcceleration magneticJerk : ℝ}
    (hε : 0 < ε) (rate : currentRate = -ν * size)
    (ampere : ε * electricAcceleration = -currentRate)
    (faraday : magneticJerk = -electricAcceleration) :
    magneticJerk = -(ν * size / ε) := by
  rw [faraday, neg_inj, eq_div_iff hε.ne']
  linarith only [mul_comm electricAcceleration ε, ampere, rate]

/-- A positive lower bound on the third derivative integrates to a magnetic
departure on a finite prefix. Apply with the negative potential pairing and
half its strictly positive third derivative at launch. -/
theorem cubic_departure {W : ℝ → ℝ} {t A : ℝ} (ht : 0 < t) (smooth : ContDiff ℝ 3 W)
    (flat : ∀ i ≤ 2, iteratedDeriv i W 0 = 0)
    (drive : ∀ s ∈ Ioo 0 t, A ≤ iteratedDeriv 3 W s) :
    A * t ^ 3 / 6 ≤ W t := by
  have hz : taylorWithinEval W 2 (uIcc 0 t) 0 t = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have h₂ := Finset.mem_range_succ_iff.mp hi
    have h₃ : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne)
      (smooth.contDiffAt.of_le h₃) left_mem_uIcc, flat i h₂, smul_zero]
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ht.ne
    smooth.contDiffOn
  change min 0 t < s ∧ s < max 0 t at hs
  rw [min_eq_left ht.le, max_eq_right ht.le] at hs
  rw [hz, sub_zero, sub_zero] at he
  rw [he]
  norm_num
  gcongr
  exact drive s hs

end PlasmaLean.Design.ColdMantleCurrent
