/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.SynchronizedBuffer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Pressure and incidence for regenerated wall populations

The envelope can be applied to a disjoint union of species and to a
normalized surface or time average. No temporal or spatial regularity of
the collision frequency enters the angular integral.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GrazingEnvelope
open MeasureTheory Set Filter

/-- A variable-rate characteristic source is bounded by its radial
majorant whenever its integrating-factor weight has mass at most one. -/
theorem source_envelope {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a g : X → ℝ) {cap : ℝ} (nonneg : 0 ≤ cap) (ha : Integrable a μ)
    (hg : Integrable (fun s => a s * g s) μ) (mass : (∫ s, a s ∂μ) ≤ 1)
    (kernel : ∀ᵐ s ∂μ, 0 ≤ a s ∧ g s ≤ cap) : (∫ s, a s * g s ∂μ) ≤ cap := by
  have cmp := integral_mono_ae hg (ha.mul_const cap) (by
    filter_upwards [kernel] with s h
    exact mul_le_mul_of_nonneg_left h.2 h.1)
  rw [integral_mul_const] at cmp
  linarith [mul_le_mul_of_nonneg_right mass nonneg]

/-- The negative part of the cosine multiplier is a triangle under the
uniform law of absolute normal cosine on the unit sphere. -/
theorem cosine_triangle {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) :
    (∫ z in (0 : ℝ)..1, max (y - z) 0) = y ^ 2 / 2 := by
  have f : Continuous (fun z : ℝ => max (y - z) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (f.intervalIntegrable 0 y)
    (f.intervalIntegrable y 1)]
  have l : (∫ z in (0 : ℝ)..y, max (y-z) 0) = ∫ z in (0 : ℝ)..y, y-z :=
    intervalIntegral.integral_congr (fun x hx => max_eq_left (by
      rw [uIcc_of_le lo] at hx; linarith [hx.2]))
  have h : (∫ z in y..1, max (y-z) 0) = ∫ _ in y..(1 : ℝ), (0 : ℝ) :=
    intervalIntegral.integral_congr (fun x hx => max_eq_right (by
      rw [uIcc_of_le hi] at hx; linarith [hx.1]))
  rw [l,h,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (show Continuous (fun z : ℝ => z) by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_const]
  simp
  ring

/-- Angular filling minimizing normal incidence at fixed mass. The
mass and cost use a single uniform absolute-cosine coordinate. -/
theorem angular_bathtub {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) (g : ℝ → ℝ)
    (mass : (∫ z in (0 : ℝ)..1, g z) = y)
    (hg : IntervalIntegrable g volume 0 1)
    (cost : IntervalIntegrable (fun z => z * g z) volume 0 1)
    (occupation : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ g z ∧ g z ≤ 1) :
    y ^ 2 / 2 ≤ ∫ z in (0 : ℝ)..1, z * g z := by
  have ht : Continuous (fun z : ℝ => max (y-z) 0) := by fun_prop
  have lower := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    ((hg.const_mul y).sub (ht.intervalIntegrable _ _)) cost (fun z hz => by
      have h := occupation z hz
      by_cases hzy : z ≤ y
      · simp only [max_eq_left (sub_nonneg.mpr hzy)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hzy) (sub_nonneg.mpr h.2)]
      · simp only [max_eq_right (by linarith : y - z ≤ 0), sub_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hzy) h.1)
  change (∫ z in (0 : ℝ)..1, y * g z - max (y-z) 0) ≤ _ at lower
  rw [intervalIntegral.integral_sub (hg.const_mul y) (ht.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mass, cosine_triangle lo hi] at lower
  linarith

/-- The relativistic radial weight after the angular estimate is at
most twice momentum radius divided by nine. -/
theorem pressure_weight {r v K : ℝ} (rpos : 0 ≤ r) (speed : 0 < v) (energy : 0 < K)
    (massShell : r * v ≤ 2 * K) : (r * v / 3) ^ 2 / (K * v) ≤ 2 * r / 9 := by
  apply (div_le_iff₀ (mul_pos energy speed)).mpr
  nlinarith [mul_le_mul_of_nonneg_right massShell (mul_nonneg rpos speed.le)]

/-- Cauchy–Schwarz over all radii, species and measured wall events.
Here 'a' is the occupation fraction times sqrt(K v); 'b' is w/sqrt(K v). -/
theorem incidence_pressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : X → ℝ) {Q P momentum : ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (pa : 0 ≤ᵐ[μ] a) (pb : 0 ≤ᵐ[μ] b) (positive : 0 ≤ P)
    (pressure : P = ∫ x, a x * b x ∂μ)
    (angular : (∫ x, a x ^ 2 ∂μ) ≤ 4 * Q)
    (radial : (∫ x, b x ^ 2 ∂μ) ≤ 2 * momentum / 9) : P ^ 2 ≤ 8 * Q * momentum / 9 := by
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hp pa pb
    (by simpa using ha) (by simpa using hb)
  have hp' : P ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
    simpa only [pressure, Real.sqrt_eq_rpow, Real.rpow_two, one_div] using cs
  have ax : 0 ≤ ∫ x, a x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have bx : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsq := (sq_le_sq₀ positive (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hp'
  rw [mul_pow, Real.sq_sqrt ax, Real.sq_sqrt bx] at hsq
  have h := mul_le_mul angular radial bx (ax.trans angular)
  linarith

/-- In eV and eV/c, the thermal tilt's possible work is at most one
eighth of kinetic energy plus 17 eV for D, T, electrons and alpha ash. -/
theorem boost_work {K r m β : ℝ} (energy : 0 ≤ K) (rad : 0 ≤ r)
    (mass : m ≤ 3.73e9) (speed : β ≤ 0.0000334) (massShell : r ^ 2 = K ^ 2 + 2 * m * K) :
    β * r ≤ K / 8 + 17 := by
  have small := mul_le_mul_of_nonneg_right speed rad
  have square : (0.0000334 * r) ^ 2 ≤ (K / 8 + 17) ^ 2 := by
    nlinarith only [sq_nonneg (K - 132), sq_nonneg K,
      mul_le_mul_of_nonneg_right mass energy, massShell, energy]
  have cmp := (sq_le_sq₀ (show 0 ≤ 0.0000334 * r by positivity)
    (show 0 ≤ K / 8 + 17 by positivity)).mp square
  exact small.trans cmp

/-- The common radial 470 eV envelope has count below eighteen times
the measured local count bound, including the worst admissible tilt. -/
theorem gain_factor {partition : ℝ} (ratio : partition ≤ 14.3) :
    Real.exp (17 / 80) * partition < 18 := by
  have h := Real.add_one_le_exp (-(17 / 160 : ℝ))
  rw [Real.exp_neg] at h
  have pos := Real.exp_pos (17 / 160)
  have inv : (143 / 160 : ℝ) ≤ 1 / Real.exp (17 / 160) := by rw [one_div]; linarith
  have bound : Real.exp (17 / 160) ≤ 160 / 143 := by
    have e := (le_div_iff₀ pos).mp inv
    linarith
  have e₂ := (sq_le_sq₀ pos.le (show (0 : ℝ) ≤ 160 / 143 by norm_num)).mpr bound
  rw [show (17 / 80 : ℝ) = 17/160 + 17/160 by norm_num, Real.exp_add]
  have product := mul_le_mul_of_nonneg_left ratio (mul_nonneg pos.le pos.le)
  nlinarith only [e₂, product]

/-- Mean radius of any 470 eV radial target from the energy and
mass-shell bounds, converting its momentum to SI units. -/
theorem thermal_radius {r : ℝ} (bound : r ≤
    (3 * 470 + Real.sqrt (6 * 3.73e9 * 470)) * 1.602176634e-19 / 299792458) :
    r < 1.8e-21 := by
  have h : Real.sqrt (6 * 3.73e9 * 470) ≤ 3.25e6 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  linarith


/-- Momentum budget for all source populations, including fusion-born
alphas dominated by a radial positive binary source. -/
theorem material_budget {momentum BGK ash nD nT : ℝ} (Dpos : 0 ≤ nD) (Tpos : 0 ≤ nT)
    (Dcount : nD ≤ 18 * 1.505e22 + 7.525e21) (Tcount : nT ≤ 18 * 1.505e22 + 7.525e21)
    (gains : BGK ≤ 18 * (5 * 1.505e22) * 1.8e-21)
    (birth : ash ≤ 1.2e-19 * 1.5 * 1.8e-21 * (nD * nT))
    (ledger : momentum ≤ BGK + ash) : momentum < 2.512e7 := by
  have n := mul_le_mul Dcount Tcount Tpos (Dpos.trans Dcount)
  linarith

/-- A compliant wall and a pressure-bearing closed core would require
substantially larger source envelopes, for any collision schedule. -/
theorem required_envelope {P Q momentum : ℝ} (pressure : 155000 ≤ P)
    (cap : Q ≤ 600) (nonneg : 0 ≤ momentum)
    (incidence : P ^ 2 ≤ 8 * Q * momentum / 9) : 4.504e7 < momentum := by
  have hs := (sq_le_sq₀ (by norm_num : 0 ≤ (155000 : ℝ)) (by linarith)).mpr pressure
  have hc := mul_le_mul_of_nonneg_right cap nonneg
  linarith

/-- Contradiction in pascals at the actual hot readout. -/
theorem wall_pressure_cap {old fresh Q momentum : ℝ} (launch : old ≤ 481000)
    (wall : Q ≤ 600) (nonneg : 0 ≤ momentum) (envelope : momentum < 2.512e7)
    (incidence : fresh ^ 2 ≤ 8 * Q * momentum / 9) : old + fresh < 597000 := by
  have h := mul_le_mul_of_nonneg_right wall nonneg
  by_contra! bad
  have big : 116000 ≤ fresh := by linarith
  have sq := (sq_le_sq₀ (by norm_num : 0 ≤ (116000 : ℝ)) (by linarith)).mpr big
  linarith

/-- In the concrete envelope regime, maintaining the terminal hot
pressure puts the gross incidence beyond the physical wall allowance. -/
theorem wall_flux_floor {fresh Q momentum : ℝ} (freshNeeded : 155000 ≤ fresh)
    (positive : 0 ≤ momentum) (cap : momentum ≤ 2.512e7)
    (incidence : fresh ^ 2 ≤ 8 * Q * momentum / 9) : 1075 < Q := by
  by_contra! low
  have h₁ := mul_le_mul_of_nonneg_right low positive
  have h₂ := (sq_le_sq₀ (by norm_num : 0 ≤ (155000 : ℝ)) (by linarith)).mpr freshNeeded
  linarith

/-- The contract tests the same late operating time as the measured
pressure and normalized surface incidence. -/
theorem no_operating_pulse {V : NNReal} {history : Contract.PulseHistory 1.5}
    {t fresh Q momentum : ℝ} (time : t ∈ Icc (0 : ℝ) 1.5)
    (freshNeeded : 155000 ≤ fresh) (positive : 0 ≤ momentum) (cap : momentum ≤ 2.512e7)
    (incidence : fresh ^ 2 ≤ 8 * Q * momentum / 9) (readout : Q ≤ history.wallHeatFlux t) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  intro met
  have h := ((met.maintained.2.wall t time).2).2
  change history.wallHeatFlux t ≤ 600 at h
  linarith only [wall_flux_floor freshNeeded positive cap incidence, readout, h]


end PlasmaLean.Design.GrazingEnvelope
