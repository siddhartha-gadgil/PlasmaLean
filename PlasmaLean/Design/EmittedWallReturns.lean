/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MagnetizedWallRefill
public import PlasmaLean.Design.OppositeBulkDrifts

/-!
# Counting gross wall impacts from locally emitted electrons

The phase-volume crossing formula and the persistence of transverse cyclotron
flights on the physical wall are derived in N-376. Here the emitting measure
can vary from point to point, independently of the other emission measures.
-/

public section
noncomputable section

namespace PlasmaLean.Design.EmittedWallReturns
open MeasureTheory Set
open PlasmaLean.Contract

/-- Lower bound on the weighted energy of source particles, counting each
surviving crossing. The measure includes the local emission rate. -/
theorem source_crossings {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (energy returns : X → ℝ) {emin rmin : ℝ} (energy_pos : 0 ≤ emin)
    (low_energy : ∀ᵐ x ∂μ, emin ≤ energy x) (low_returns : ∀ᵐ x ∂μ, rmin ≤ returns x)
    (nonneg : ∀ᵐ x ∂μ, 0 ≤ returns x)
    (h₁ : Integrable (fun _ : X => emin * rmin) μ)
    (h₂ : Integrable (fun x => energy x * returns x) μ) :
    emin * rmin * μ.real univ ≤ ∫ x, energy x * returns x ∂μ := by
  have h := integral_mono_ae h₁ h₂ (by
    filter_upwards [low_energy, low_returns, nonneg] with x he hr hp
    exact (mul_le_mul_of_nonneg_left hr energy_pos).trans (mul_le_mul_of_nonneg_right he hp))
  simpa [integral_const, smul_eq_mul, mul_comm] using h

/-- The cylinder's conserved angular momentum bounds the magnitude of the
azimuthal momentum at a later impact by the initial magnitude plus a depth
allowance. All momenta use the same thermal unit. -/
theorem normal_impact_margin {n az wallAz wallN offset : ℝ}
    (haz : 0 ≤ az) (hw : 0 ≤ wallAz) (hoff : 0 ≤ offset)
    (transport : wallAz ≤ az + offset)
    (energy : wallN ^ 2 + wallAz ^ 2 = n ^ 2 + az ^ 2) :
    n ^ 2 - (2 * az * offset + offset ^ 2) ≤ wallN ^ 2 := by
  have hsq := sq_le_sq' (by linarith : -(az + offset) ≤ wallAz) transport
  nlinarith

/-- The four source shells have a strictly positive normal momentum margin
after paying for every allowed direction of the collective velocity. -/
theorem four_transverse_margins :
    ∀ (d t : ℝ), (d = 0.25 ∧ t = 0.65) ∨ (d = 0.5 ∧ t = 0.92) ∨
      (d = 1 ∧ t = 1.30) ∨ (d = 1.5 ∧ t = 1.58) →
      0.02 < (t - 0.002)^2 - 2 * 10.5 * (0.075 * d) - (0.075 * d)^2 := by
  intro d t h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- A centered interval of prescribed width captures the most mass for every
continuous density decreasing with absolute value. The mean drift is arbitrary. -/
theorem centered_interval (g : ℝ → ℝ) (cont : Continuous g)
    (radial : ∀ u v : ℝ, |u| ≤ |v| → g v ≤ g u)
    {a : ℝ} (ha : 0 ≤ a) (m : ℝ) :
    (∫ z in (m - a)..(m + a), g z) ≤ ∫ z in (-a)..a, g z := by
  let F (u : ℝ) := ∫ z in (0 : ℝ)..u, g z
  let H (u : ℝ) := F (u + a) - F (u - a)
  have hF (u : ℝ) : HasDerivAt F (g u) u := (cont.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hH (u : ℝ) : HasDerivAt H (g (u + a) - g (u - a)) u := by
    simpa [H, Function.comp_def] using
      (((hF (u + a)).comp u ((hasDerivAt_id u).add_const a)).fun_sub
        ((hF (u - a)).comp u ((hasDerivAt_id u).sub_const a)))
  have hpos : AntitoneOn H (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hH u).continuousAt.continuousWithinAt)
      (fun u _ => (hH u).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(hH u).deriv]
    apply sub_nonpos.mpr (radial _ _ _)
    rw [abs_of_nonneg (by linarith : 0 ≤ u + a), abs_le]
    constructor <;> linarith
  have hneg : MonotoneOn H (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun u _ => (hH u).continuousAt.continuousWithinAt)
      (fun u _ => (hH u).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : u ≤ 0 := interior_subset hu
    rw [(hH u).deriv]
    apply sub_nonneg.mpr (radial _ _ _)
    rw [abs_of_nonpos (by linarith : u - a ≤ 0), abs_le]
    constructor <;> linarith
  have bound : H m ≤ H 0 := by
    rcases le_total 0 m with hm | hm
    · exact hpos (by simp) hm hm
    · exact hneg hm (by simp) hm
  have rep (u : ℝ) : H u = ∫ z in (u - a)..(u + a), g z := by
    have add := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (cont.intervalIntegrable 0 (u - a)) (cont.intervalIntegrable (u - a) (u + a))
    dsimp [H, F]
    linarith only [add]
  simpa only [rep, zero_add, zero_sub] using bound

/-- A polynomial upper bound on the Gaussian probability in a centered
interval, with 0.8 rounding the density normalization upwards. -/
def centralBound (a : ℝ) : ℝ :=
  0.8 * (a - a^3 / 6 + a^5 / 40 - a^7 / 336 + a^9 / 3456)

/-- Gaussian shell probabilities after removing the energy and frame cuts,
including the conservative 0.99 lab density factor. -/
theorem four_emission_fractions :
    0.44 ≤ 0.99 * (1 - centralBound 0.65 - 0.065) ∧
    0.28 ≤ 0.99 * (1 - centralBound 0.92 - 0.065) ∧
    0.12 ≤ 0.99 * (1 - centralBound 1.30 - 0.065) ∧
    0.04 ≤ 0.99 * (1 - centralBound 1.58 - 0.065) := by
  norm_num [centralBound]

/-- Rest-frame counts in four disjoint physical depth intervals give a
lower bound per unit wall area, in nanometres times proper density. -/
theorem active_depth {a b c d : ℝ} (ha : 0.44 ≤ a) (hb : 0.28 ≤ b)
    (hc : 0.12 ≤ c) (hd : 0.04 ≤ d) :
    0.2556 ≤ (0.25 - 0.01) * a + (0.5 - 0.25) * b + 0.5 * c + 0.5 * d := by
  linarith

/-- A first block of repeated impacts is available for all births in the
first three quarters of the gate. A second block is available for births
in the first half. -/
theorem exposure {early later : ℝ} (h₁ : 0.68 ≤ early) (h₂ : 0.47 ≤ later) :
    37250000000 ≤ 50000000000 * (0.75 * early + 0.5 * later) := by linarith

/-- Mean gross wall power in SI units; the depth conversion is nm to m.
The rate of creation is one inverse second. -/
theorem mean_power {fraction mean : ℝ} (covered : 0.72 ≤ fraction)
    (measured : fraction * (0.99 * 40000000000000000000000 *
      (0.2556 / 1000000000) * (0.014 * (1.602 / 10 ^ 19)) * 37250000000) ≤ mean) :
    600 < mean := by
  norm_num at measured
  linarith

theorem full_power {mean : ℝ} (measured : 0.99 * 40000000000000000000000 *
      (0.2556 / 1000000000) * (0.014 * (1.602 / 10 ^ 19)) * 37250000000 ≤ mean) :
    845 < mean := by norm_num at measured; linarith

/-- A gate-average incidence measurement excludes the native pointwise
wall cap, by integrating the latter over the same gate. -/
theorem no_operating_pulse {V : NNReal} {h : PulseHistory 1.5}
    (integrable : IntervalIntegrable h.wallHeatFlux volume 0 1.5)
    (incidence : 600 * 1.5 < ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro pulse
  have bound := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1.5)
    integrable (intervalIntegrable_const (c := (600 : ℝ))) (fun t ht => by
      have cap := ((pulse.maintained.2.wall t ht).2).2
      exact (show h.wallHeatFlux t ≤ 600 from cap))
  rw [intervalIntegral.integral_const] at bound
  norm_num at bound incidence
  linarith

end PlasmaLean.Design.EmittedWallReturns
