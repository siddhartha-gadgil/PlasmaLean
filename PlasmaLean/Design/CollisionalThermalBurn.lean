/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import PlasmaLean.Theory.Stability.TiltedWallPulse
import Mathlib.Tactic

/-! # Fuel burn under scattering that preserves a thermal reference distribution

Reaction losses transported by a positive collision evolution leave subprobabilities
dominated by the unreacted thermal laws. A bounded portion of the microscopic kernel
therefore remains available for fusion even if loss selectively depletes the most
reactive particles. Each species' normalized initial density is one.
-/

public section
namespace PlasmaLean.Design.CollisionalThermalBurn

open MeasureTheory Set

/-- Positivity in the variation-of-constants formula compares the surviving density to
the collision-only reference. The source is the transported, nonnegative reaction sink. -/
theorem survivor_le_reference {T : ℝ} (hT : 0 ≤ T) (sink : ℝ → ℝ)
    {survivor reference : ℝ} (mild : survivor = reference - ∫ s in (0 : ℝ)..T, sink s)
    (positive : ∀ s ∈ Icc 0 T, 0 ≤ sink s) : survivor ≤ reference := by
  linarith only [mild, intervalIntegral.integral_nonneg (μ := volume) hT positive]

/-- Incoming fuel ions are independently drawn from their surviving one-particle laws.
The loss in pair mass is therefore 2b−b², even with velocity-changing collisions. -/
theorem pair_survival {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (D : X → ℝ) (T : Y → ℝ) {b : ℝ}
    (hD : ∫ x, D x ∂μ = 1 - b) (hT : ∫ y, T y ∂ν = 1 - b) :
    ∫ z, D z.1 * T z.2 ∂μ.prod ν = (1 - b) ^ 2 := by
  rw [integral_prod_mul, hD, hT, pow_two]

/-- A clipped kernel is a nonnegative lower response on a thermal reference pair.
The estimate permits arbitrary velocity-dependent selective loss. -/
theorem clipped_rate {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (k w : X → ℝ) {cap : ℝ} (hk : Integrable k μ) (hw : Integrable w μ)
    (hkw : Integrable (fun x => k x * w x) μ)
    (clip : ∀ᵐ x ∂μ, k x ≤ cap) (survives : ∀ᵐ x ∂μ, w x ≤ 1) :
    (∫ x, k x ∂μ) - cap * (1 - ∫ x, w x ∂μ) ≤ ∫ x, k x * w x ∂μ := by
  have hi := integral_mono_ae (hk.sub hkw) (((integrable_const (1 : ℝ)).sub hw).const_mul cap)
    (show (fun x => k x - k x * w x) ≤ᵐ[μ] (fun x => cap * (1 - w x)) from by
      filter_upwards [clip, survives] with x hx wx
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr wx)])
  have one : μ.real univ = 1 := by simp [Measure.real]
  simp only [Pi.sub_apply, integral_sub hk hkw, integral_const_mul,
    integral_sub (integrable_const (1 : ℝ)) hw, integral_const,
    one, one_smul] at hi
  linarith only [hi]

/-- At a 75 keV cutoff, a 15 keV Maxwell–Jüttner reference with at most four
percent missing mass retains enough of its half pressure trace for 10 keV fuel.
The quadratic estimate avoids any restriction on the momentum of a removed ion. -/
theorem retained_pressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (q w : X → ℝ) (hq : Integrable q μ) (hw : Integrable w μ)
    (hqw : Integrable (fun x => q x * w x) μ) (hsq : Integrable (fun x => q x ^ 2) μ)
    (weight : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) (mass : 0.96 ≤ ∫ x, w x ∂μ)
    (mean : ∫ x, q x ∂μ = 22.5) (moment : (∫ x, q x ^ 2 ∂μ) ≤ 843.75) :
    16.68 < ∫ x, q x * w x ∂μ := by
  have hi := integral_mono_ae (hq.sub hqw)
    ((((integrable_const (1 : ℝ)).sub hw).const_mul 75).add (hsq.div_const 300))
    (show (fun x => q x - q x * w x) ≤ᵐ[μ]
      (fun x => 75 * (1 - w x) + q x ^ 2 / 300) from by
      filter_upwards [weight] with x hx
      nlinarith only [mul_nonneg (sq_nonneg (q x - 150)) (sub_nonneg.mpr hx.2),
        mul_nonneg (sq_nonneg (q x)) hx.1])
  have one : μ.real univ = 1 := by simp [Measure.real]
  have i₁ : Integrable (fun x => 75 * (1 - w x)) μ :=
    ((integrable_const (1 : ℝ)).sub hw).const_mul 75
  have i₂ : Integrable (fun x => q x ^ 2 / 300) μ := hsq.div_const 300
  change (∫ x, q x - q x * w x ∂μ) ≤ ∫ x, 75 * (1 - w x) + q x ^ 2 / 300 ∂μ at hi
  rw [integral_sub hq hqw, integral_add i₁ i₂, integral_const_mul, integral_div,
    integral_sub (integrable_const (1 : ℝ)) hw, integral_const, one, one_smul, mean] at hi
  linarith only [hi, mass, moment]

/-- Units of the clipped response are 10⁻²² m³/s. At an initial 5×10¹⁹ m⁻³
of each fuel, the integrating factor proves a four-percent crossing by five seconds. -/
theorem four_percent_by_five (b db : ℝ → ℝ) (hb : b 0 = 0)
    (cont : ContinuousOn b (Icc 0 5)) (diff : ∀ t ∈ Ioo 0 5, HasDerivAt b (db t) t)
    (rate : ∀ t ∈ Ioo 0 5, 0.005 * (2.10 - 10 * (1 - (1 - b t) ^ 2)) ≤ db t) :
    0.04 < b 5 := by
  have compare := Stability.TiltedWallPulse.energy_comparison (F := fun t => 0.105 - b t)
    (dF := fun t => -db t) (k := -0.1) (continuousOn_const.sub cont)
    (fun t ht => (diff t ht).const_sub 0.105)
    (fun t ht => by nlinarith only [rate t ht, sq_nonneg (b t)])
    (t := 5) (by constructor <;> norm_num)
  norm_num [hb, Real.exp_neg] at compare
  have pos := Real.exp_pos (0.5 : ℝ)
  have lower := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5)
  by_contra! bad
  have low : (0.065 : ℝ) ≤ 0.105 * (Real.exp 0.5)⁻¹ := by linarith only [bad, compare]
  rw [← div_eq_mul_inv] at low
  linarith only [(le_div_iff₀ pos).mp low, lower]

/-- For a channel accepting at most 200 keV per incident ion, the positive net
heat added to the two fuel populations through their four-percent crossing is
at most 16 keV per initially loaded pair. The surviving energy is bounded by
the reference because both surviving distributions are dominated by it. -/
theorem bath_heat_at_gate {start stored netHeat consumed events : ℝ}
    (balance : stored = start + netHeat - consumed) (dominated : stored ≤ start)
    (accepted : consumed ≤ 400 * events) (gate : events ≤ 0.04) :
    netHeat ≤ 16 := by
  linarith only [balance, dominated, accepted, gate]

/-- The complete thermal response upper bound limits depletion at every time,
including after collisions. At this density the four-percent crossing needs
at least 25/9 seconds, even if the chosen horizon is the crossing itself. -/
theorem first_gate_lower {T : ℝ} (hT : 0 < T) (b : ℝ → ℝ) (hb : b 0 = 0)
    (cont : ContinuousOn b (Icc 0 T)) (diff : DifferentiableOn ℝ b (Ioo 0 T))
    (rate : ∀ t ∈ Ioo 0 T, deriv b t ≤ 0.005 * 2.88) (gate : 0.04 ≤ b T) :
    25 / 9 ≤ T := by
  obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope b hT cont diff
  have hd := rate t ht
  rw [hs, hb, sub_zero, sub_zero] at hd
  linarith only [(div_le_iff₀ hT).mp hd, gate]

/-- With 99% of loaded fuel on the causal plateau the total eventually
collected *intact* neutron energy of every event up to the gate cannot repay
the 90 keV thermal startup at a 20% efficiency product. Length and time are
in light-seconds and seconds. Edge fuel is allowed to burn completely. -/
theorem intact_cycle_below_startup {T share visible edge credit : ℝ}
    (clock : 25 / 9 ≤ T) (deep : 0.99 ≤ share) (hv : 0 ≤ visible)
    (ends : 2 * T * visible ≤ 180 * (1 - share)) (fuel : edge ≤ 1 - share)
    (budget : credit ≤ 200 * 18 * (0.04 * visible + edge)) : credit < 83 := by
  have scaled := mul_le_mul_of_nonneg_right clock hv
  nlinarith only [ends, scaled, deep, fuel, budget]

/-- Relativistic two-body kinematics in MeV and c=1. The lab momentum is bounded using
the least singular value (one) of the spatial part of a boost. -/
theorem alpha_pressure_per_birth {p μβ Ecm Elab labMomentum pressure : ℝ}
    (hp : 160 ≤ p) (hb : 0 ≤ μβ) (hb' : μβ ≤ 0.01502) (hc : Ecm ≤ 3750)
    (boost : p - μβ * Ecm ≤ labMomentum) (he : 0 < Elab) (he' : Elab ≤ 3750)
    (contribution : labMomentum ^ 2 / (3 * Elab) ≤ pressure) : 0.95 < pressure := by
  have bound : μβ * Ecm ≤ 0.01502 * 3750 :=
    (mul_le_mul_of_nonneg_left hc hb).trans (mul_le_mul_of_nonneg_right hb' (by norm_num))
  have pmin : (103.675 : ℝ) ≤ labMomentum := by linarith
  have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 103.675) pmin 2
  have strict : 0.95 < labMomentum ^ 2 / (3 * Elab) := by
    apply (lt_div_iff₀ (by positivity)).2
    linarith only [sq, he']
  exact strict.trans_le contribution

/-- At the four-percent gate, two fuel species each retain half-pressure
trace 16.68 keV per starting ion. Two 15 keV electrons and retained charged
alphas contribute the remaining terms, in keV per initial pair. -/
theorem gate_pressure_pascal {pressure : ℝ}
    (stress : 5e19 * 1.602176634e-16 * (2 * (2 / 3 * 16.68) + 30 + 0.04 * 950) ≤ pressure) :
    722000 < pressure := by linarith only [stress]

/-- If this physical excess pressure occupies 75% of the marked volume
and the marked cut flux is retained, the weak transverse virial requires
a peak above 5.12 T. This implication requires a static equilibrium. -/
theorem gate_field_floor {δ μ fluxSq mean cap : ℝ} (hδ : δ ≤ 0.001)
    (hμ : 0.00000125 ≤ μ) (hf : (4.999 : ℝ) ^ 2 ≤ fluxSq)
    (hp : 0.75 * 722000 ≤ mean) (hc : 0 ≤ cap)
    (weak : fluxSq + μ * (2 - δ) * mean ≤ (1 + δ) * cap) : (5.12 : ℝ) ^ 2 < cap := by
  by_contra! small
  have hbend : 1.999 ≤ 2 - δ := by linarith only [hδ]
  have product : 0 ≤ μ * (2 - δ) := mul_nonneg (by linarith only [hμ]) (by linarith only [hbend])
  have low : (0.00000125 : ℝ) * 1.999 * (0.75 * 722000) ≤ μ * (2 - δ) * mean := by
    gcongr
  have upper := (mul_le_mul_of_nonneg_right (by linarith only [hδ] : 1 + δ ≤ 1.001) hc).trans
    (mul_le_mul_of_nonneg_left small (by norm_num))
  linarith only [low, upper, hf, weak]

end PlasmaLean.Design.CollisionalThermalBurn
