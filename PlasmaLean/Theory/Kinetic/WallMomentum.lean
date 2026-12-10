/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# A half-range pressure bound for one-way particle energy flux

The finite measure is the incoming species-mass-weighted trace. Its real
mass is a mass density and its second moment in normal speed is a momentum
flux. Taking an incident energy at least half the third normal moment allows
arbitrary tangential velocities. The reflection or absorption assumptions
enter as explicit relations between half-range moments and normal pressure.
-/

public section
namespace PlasmaLean.WallMomentum

open MeasureTheory Set

/-- Across a freely traversable moving interface, the kinetic transport jump condition
equates the two relative normal flux traces. Their second normal moments therefore agree,
even if the velocity measure charges grazing particles. Species masses may be incorporated
in the measure. The existence of the kinetic traces is an input. -/
theorem normal_pressure_transmission {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w fInner fOuter : X → ℝ)
    (hflux : ∀ᵐ x ∂μ, w x * fInner x = w x * fOuter x) :
    (∫ x, w x ^ 2 * fInner x ∂μ) = ∫ x, w x ^ 2 * fOuter x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hflux] with x hx
  simpa only [sq, mul_assoc] using congrArg (w x * ·) hx

/-- A positive normal kinetic pressure at the inner trace is incompatible with free
transmission to vacuum. This conclusion needs neither a Maxwellian nor tangency of B. -/
theorem no_positive_pressure_to_vacuum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w fInner : X → ℝ)
    (hp : 0 < ∫ x, w x ^ 2 * fInner x ∂μ) :
    ¬ (∀ᵐ x ∂μ, w x * fInner x = w x * 0) := by
  intro hflux
  have h := normal_pressure_transmission μ w fInner (fun _ => 0) hflux
  simp only [mul_zero, integral_zero] at h
  exact hp.ne' h

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {v : X → ℝ} {ρ p F : ℝ}

/-- Integrating the tangent quadratic to the cubic gives the moment form of Hölder. -/
theorem cubic_moment_support (hv : ∀ᵐ x ∂ν, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) ν) (h₃ : Integrable (fun x => v x ^ 3) ν)
    {c : ℝ} (hc : 0 ≤ c) :
    3 * c * (∫ x, v x ^ 2 ∂ν) - ν.real univ * c ^ 3 ≤ 2 * (∫ x, v x ^ 3 ∂ν) := by
  have h := integral_mono_ae ((h₂.const_mul (3 * c)).sub (integrable_const (c ^ 3)))
    (h₃.const_mul 2) (hv.mono fun x hx => by
      dsimp
      nlinarith only [mul_nonneg (sq_nonneg (v x - c)) (show 0 ≤ 2 * v x + c by linarith)])
  simpa only [Pi.sub_apply, integral_sub (h₂.const_mul (3 * c)) (integrable_const (c ^ 3)),
    integral_const_mul, integral_const, smul_eq_mul] using h

/-- If total pressure is covered by factor times the incoming second moment, and the
corresponding scaled incoming mass is at most the density limit, then the incident kinetic
flux satisfies the sharp bound. The factor is two for a specular wall and one for absorption. -/
theorem incident_moment_bound (hv : ∀ᵐ x ∂ν, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) ν) (h₃ : Integrable (fun x => v x ^ 3) ν)
    {factor : ℝ} (hf : 0 < factor) (hρ : 0 < ρ) (hp : 0 ≤ p)
    (hmass : factor * ν.real univ ≤ ρ)
    (hpressure : p ≤ factor * (∫ x, v x ^ 2 ∂ν)) (hflux : (∫ x, v x ^ 3 ∂ν) ≤ 2 * F) :
    p * Real.sqrt (p / ρ) ≤ 2 * factor * F := by
  let c := Real.sqrt (p / ρ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hsq : c ^ 2 * ρ = p :=
    (eq_div_iff hρ.ne').mp (Real.sq_sqrt (div_nonneg hp hρ.le))
  change p * c ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left (cubic_moment_support hv h₂ h₃ hc) hf.le,
    mul_le_mul_of_nonneg_left hpressure (show 0 ≤ 3 * c by linarith),
    mul_le_mul_of_nonneg_left hmass (pow_nonneg hc 3),
    mul_le_mul_of_nonneg_left hflux (show 0 ≤ 2 * factor by linarith),
    congrArg (fun z => c * z) hsq]

/-- Reflection pairs incoming and outgoing second moments and pairs their nongrazing masses. -/
theorem specular_incident (hv : ∀ᵐ x ∂ν, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) ν) (h₃ : Integrable (fun x => v x ^ 3) ν)
    (hρ : 0 < ρ) (hp : 0 ≤ p) (hmass : 2 * ν.real univ ≤ ρ)
    (hpressure : p ≤ 2 * (∫ x, v x ^ 2 ∂ν)) (hflux : (∫ x, v x ^ 3 ∂ν) ≤ 2 * F) :
    p * Real.sqrt (p / ρ) / 4 ≤ F := by
  linarith only [incident_moment_bound hv h₂ h₃ (by norm_num : (0 : ℝ) < 2)
    hρ hp hmass hpressure hflux]

/-- For pure absorption the incoming distribution supplies all the particle momentum flux. -/
theorem absorbing_incident (hv : ∀ᵐ x ∂ν, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) ν) (h₃ : Integrable (fun x => v x ^ 3) ν)
    (hρ : 0 < ρ) (hp : 0 ≤ p) (hmass : ν.real univ ≤ ρ)
    (hpressure : p ≤ ∫ x, v x ^ 2 ∂ν) (hflux : (∫ x, v x ^ 3 ∂ν) ≤ 2 * F) :
    p * Real.sqrt (p / ρ) / 2 ≤ F := by
  have h := incident_moment_bound hv h₂ h₃ (by norm_num : (0 : ℝ) < 1) hρ hp
    (by simpa using hmass) (by simpa using hpressure) hflux
  linarith only [h]

/-- On the full trace, take absolute normal speed. Passivity bounds returned kinetic energy
by incoming kinetic energy even for a scattering law that changes direction and species. -/
theorem passive_incident (hv : ∀ᵐ x ∂ν, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) ν) (h₃ : Integrable (fun x => v x ^ 3) ν)
    (hρ : 0 < ρ) (hp : 0 ≤ p) (hmass : ν.real univ ≤ ρ)
    (hpressure : p ≤ ∫ x, v x ^ 2 ∂ν) {returned : ℝ}
    (hflux : (∫ x, v x ^ 3 ∂ν) ≤ 2 * (F + returned)) (hpassive : returned ≤ F) :
    p * Real.sqrt (p / ρ) / 4 ≤ F := by
  linarith only [absorbing_incident hv h₂ h₃ hρ hp hmass hpressure hflux, hpassive]

/-- Equal normally incident and reflected beams with one speed attain the constant one quarter.
Here mass denotes the incoming beam's mass density. -/
theorem normal_beam_sharp {mass speed : ℝ} (hmass : 0 < mass) (hv : 0 ≤ speed) :
    (2 * mass * speed ^ 2) * Real.sqrt ((2 * mass * speed ^ 2) / (2 * mass)) / 4 =
      mass * speed ^ 3 / 2 := by
  have hn := hmass.ne'
  rw [show (2 * mass * speed ^ 2) / (2 * mass) = speed ^ 2 by field_simp, Real.sqrt_sq hv]
  ring

end PlasmaLean.WallMomentum
