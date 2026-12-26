/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WallMomentum

/-!
# Normal wall stress from joint particle and kinetic-energy budgets

The number measure can include velocity, species, wall position and pulse time.
Normal speed points out of the plasma. Weighting this measure by its positive
part counts crossings. This gives a Cauchy–Schwarz bound on momentum incident
on the wall, allowing tangential velocity, normal drift and unequal masses.
The energy budget is gross incident nonrelativistic kinetic energy. Reflection,
reemission and energy deposition require separate boundary information.

WallMomentum uses density and a third moment to bound incident power.
IsotropicWall supplies bounds from a specified isotropic energy spectrum.
The present estimate uses two measured one-way fluxes on the same trace.
-/

public section
namespace PlasmaLean.WallFluxPressure

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Weighted Cauchy–Schwarz with a pointwise energy majorant. The base measure
need not be finite. The zero-weight case is included. -/
theorem weighted_moment_sq_le (μ : Measure X) {w v e : X → ℝ}
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hv : ∀ᵐ x ∂μ, v x ^ 2 ≤ e x)
    (h₀ : Integrable w μ) (h₁ : Integrable (fun x => w x * v x) μ)
    (h₂ : Integrable (fun x => w x * e x) μ) :
    (∫ x, w x * v x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * ∫ x, w x * e x ∂μ := by
  by_cases hz : (∫ x, w x ∂μ) = 0
  · have hwz := (integral_eq_zero_iff_of_nonneg_ae hw h₀).mp hz
    have hzero : (fun x => w x * v x) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hwz] with x hx
      simp [show w x = 0 from hx]
    simp [integral_congr_ae hzero, hz]
  let c := (∫ x, w x * v x ∂μ) / ∫ x, w x ∂μ
  have hc : c * (∫ x, w x ∂μ) = ∫ x, w x * v x ∂μ := div_mul_cancel₀ _ hz
  have hs := integral_mono_ae ((h₁.const_mul (2*c)).sub (h₀.const_mul (c^2))) h₂
    (show ∀ᵐ x ∂μ, (2*c) * (w x * v x) - c^2 * w x ≤ w x * e x from by
      filter_upwards [hw, hv] with x hx hve
      nlinarith only [mul_nonneg hx (sq_nonneg (v x-c)), mul_le_mul_of_nonneg_left hve hx])
  simp only [Pi.sub_apply, integral_sub (h₁.const_mul (2*c)) (h₀.const_mul (c^2)),
    integral_const_mul] at hs
  have hs' : c^2 * (∫ x, w x ∂μ) ≤ ∫ x, w x * e x ∂μ := by
    nlinarith only [hs, congrArg (c * ·) hc]
  calc
    _ = (∫ x, w x ∂μ) * (c^2 * ∫ x, w x ∂μ) := by rw [← hc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (integral_nonneg_of_ae hw)

/-- A physical number trace, with signed outward normal velocity, full squared
speed, and the mass of each particle. For a pulse the measure includes dA dt. -/
structure IncidentTrace (X : Type*) [MeasurableSpace X] where
  /-- Phase number measure before multiplying by a crossing speed. -/
  count : Measure X
  /-- Signed velocity toward the wall in the wall rest frame. -/
  normal : X → ℝ
  /-- Squared magnitude of the full velocity in that frame. -/
  speedSq : X → ℝ
  /-- Particle mass, potentially varying by species. -/
  mass : X → ℝ
  /-- Physical masses are nonnegative. -/
  mass_nonneg : ∀ᵐ x ∂count, 0 ≤ mass x
  /-- Projection on a unit normal cannot increase the squared speed. -/
  normal_sq_le : ∀ᵐ x ∂count, normal x ^ 2 ≤ speedSq x

namespace IncidentTrace

variable (s : IncidentTrace X)

/-- Outgoing normal velocity, which weights the trace to count wall crossings. -/
@[expose] def outward (x : X) : ℝ := max (s.normal x) 0

/-- One-way outgoing count (or local particle flux when the trace is local). -/
noncomputable def numberFlux : ℝ := ∫ x, s.outward x ∂s.count

/-- Outgoing mass per area and time, or its integral over the sampled wall and time. -/
noncomputable def massFlux : ℝ := ∫ x, s.mass x * s.outward x ∂s.count

/-- Outgoing normal momentum flux, including convective momentum. -/
noncomputable def stress : ℝ := ∫ x, (s.mass x * s.outward x) * s.outward x ∂s.count

/-- Full normal kinetic stress from both directions of motion. -/
noncomputable def fullStress : ℝ := ∫ x, s.mass x * s.normal x ^ 2 ∂s.count

/-- Full incident nonrelativistic kinetic energy, with the outgoing crossing weight. -/
noncomputable def kineticFlux : ℝ := (∫ x, (s.mass x * s.outward x) * s.speedSq x ∂s.count) / 2

/-- Finite physical moments needed in the joint budget test. -/
structure Finite (s : IncidentTrace X) : Prop where
  /-- Finite outgoing particle flux. -/
  number : Integrable s.outward s.count
  /-- Finite outgoing mass flux. -/
  mass : Integrable (fun x => s.mass x * s.outward x) s.count
  /-- Finite outgoing normal stress. -/
  momentum : Integrable (fun x => (s.mass x * s.outward x) * s.outward x) s.count
  /-- Finite outgoing kinetic energy. -/
  energy : Integrable (fun x => (s.mass x * s.outward x) * s.speedSq x) s.count

/-- Sharp joint budget bound using actual mass flux, valid also for a mixture. -/
theorem stress_sq_le (hs : s.Finite) : s.stress ^ 2 ≤ 2 * s.massFlux * s.kineticFlux := by
  have hw : ∀ᵐ x ∂s.count, 0 ≤ s.mass x * s.outward x :=
    s.mass_nonneg.mono fun x hx => mul_nonneg hx (le_max_right _ _)
  have hv : ∀ᵐ x ∂s.count, s.outward x ^ 2 ≤ s.speedSq x := by
    filter_upwards [s.normal_sq_le] with x hx
    rcases le_total 0 (s.normal x) with h | h
    · simpa [outward, max_eq_left h] using hx
    · simp only [outward, max_eq_right h, zero_pow (by norm_num : 2 ≠ 0)]
      exact (sq_nonneg _).trans hx
  have ht := weighted_moment_sq_le s.count hw hv hs.mass hs.momentum hs.energy
  unfold stress massFlux kineticFlux
  linarith only [ht]

/-- A purely absorbing boundary has no particles entering the plasma at the wall. -/
def NoIncoming : Prop := ∀ᵐ x ∂s.count, 0 ≤ s.normal x

/-- Absorption identifies the observed outgoing momentum with the full normal stress. -/
theorem fullStress_eq_of_noIncoming (h : s.NoIncoming) : s.fullStress = s.stress := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [outward, max_eq_left hx, sq, mul_assoc]

/-- At one wall point and time the full trace decomposes into the centered normal
stress and the ram stress of its mass-weighted mean normal velocity. A scalar
isotropic pressure can be used when it equals this centered normal moment. -/
theorem thermal_ram_balance {u : ℝ} (hm : Integrable s.mass s.count)
    (hj : Integrable (fun x => s.mass x * s.normal x) s.count)
    (hp : Integrable (fun x => s.mass x * s.normal x ^ 2) s.count)
    (hmean : (∫ x, s.mass x * s.normal x ∂s.count) = u * ∫ x, s.mass x ∂s.count) :
    (∫ x, s.mass x * (s.normal x - u)^2 ∂s.count) +
      (∫ x, s.mass x ∂s.count) * u^2 = s.fullStress := by
  have heq : (fun x => s.mass x * (s.normal x - u)^2) =
      (fun x => s.mass x * s.normal x ^ 2 - (2*u) * (s.mass x * s.normal x) +
        u^2 * s.mass x) := by funext x; ring
  have hsub : Integrable (fun x => s.mass x * s.normal x ^ 2 -
      (2*u) * (s.mass x * s.normal x)) s.count := hp.sub (hj.const_mul (2*u))
  rw [heq, integral_add hsub (hm.const_mul (u^2)),
    integral_sub hp (hj.const_mul (2*u)), integral_const_mul, integral_const_mul, hmean,
    fullStress]
  ring

/-- Reflected and reemitted particles add a second nonnegative momentum term
to the full trace, even if the net signed number flow vanishes. -/
theorem fullStress_eq_outgoing_add_returned (hs : s.Finite)
    (hr : Integrable (fun x => s.mass x * max (-s.normal x) 0 ^ 2) s.count) :
    s.fullStress = s.stress + ∫ x, s.mass x * max (-s.normal x) 0 ^ 2 ∂s.count := by
  rw [stress, ← integral_add hs.momentum hr]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total 0 (s.normal x) with h | h
  · simp [outward, max_eq_left h, max_eq_right (neg_nonpos.mpr h), sq, mul_assoc]
  · simp [outward, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

/-- If the full stress is scalar thermal pressure plus nonnegative ram pressure,
caps on outgoing number and incident kinetic energy bound that thermal pressure.
The bound applies to totals over a common wall patch and pulse interval. -/
theorem absorbing_pressure_budget (hs : s.Finite) (ha : s.NoIncoming)
    {p ram massCap particleCap energyCap : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ ram)
    (hmatch : p + ram = s.fullStress) (hm : 0 ≤ massCap)
    (hmass : ∀ᵐ x ∂s.count, s.mass x ≤ massCap)
    (hparticles : s.numberFlux ≤ particleCap) (henergy : s.kineticFlux ≤ energyCap) :
    p ^ 2 ≤ 2 * massCap * particleCap * energyCap := by
  have hmassFlux : s.massFlux ≤ massCap * s.numberFlux := by
    have h := integral_mono_ae hs.mass (hs.number.const_mul massCap)
      (hmass.mono fun x hx => mul_le_mul_of_nonneg_right hx (le_max_right (s.normal x) 0))
    simpa [massFlux, numberFlux, integral_const_mul, outward] using h
  have hpos : 0 ≤ s.kineticFlux := by
    refine div_nonneg (integral_nonneg_of_ae ?_) (by norm_num)
    filter_upwards [s.mass_nonneg,s.normal_sq_le] with x hx hv
    exact mul_nonneg (mul_nonneg hx (le_max_right _ _)) ((sq_nonneg _).trans hv)
  have hpc : 0 ≤ particleCap :=
    (integral_nonneg fun x => le_max_right (s.normal x) 0).trans hparticles
  have hple : p ≤ s.stress := by
    rw [s.fullStress_eq_of_noIncoming ha] at hmatch
    linarith
  calc
    p^2 ≤ s.stress^2 := pow_le_pow_left₀ hp hple 2
    _ ≤ 2 * s.massFlux * s.kineticFlux := s.stress_sq_le hs
    _ ≤ 2 * (massCap * particleCap) * s.kineticFlux :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmassFlux.trans (mul_le_mul_of_nonneg_left hparticles hm)) (by norm_num)) hpos
    _ ≤ _ := by simpa only [← mul_assoc] using
        mul_le_mul_of_nonneg_left henergy (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hm hpc))

/-- Even zero signed count flow integrated over a patch and time forces zero
normal kinetic stress on an absorbing trace. Grazing particles may remain. -/
theorem absorbing_zero_net_stress (ha : s.NoIncoming) (hv : Integrable s.normal s.count)
    (hz : (∫ x, s.normal x ∂s.count) = 0) : s.fullStress = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg_ae ha hv).mp hz
  have he' : (fun x => s.mass x * s.normal x ^ 2) =ᵐ[s.count] (fun _ => 0) := by
    filter_upwards [he] with x hx
    simp [show s.normal x = 0 from hx]
  simp [fullStress, integral_congr_ae he']

/-- The same obstruction when the measured zero net flow is mass-weighted. -/
theorem absorbing_zero_net_mass_stress (ha : s.NoIncoming)
    (hv : Integrable (fun x => s.mass x * s.normal x) s.count)
    (hz : (∫ x, s.mass x * s.normal x ∂s.count) = 0) : s.fullStress = 0 := by
  have hw : ∀ᵐ x ∂s.count, 0 ≤ s.mass x * s.normal x := by
    filter_upwards [s.mass_nonneg,ha] with x hm hn
    exact mul_nonneg hm hn
  have he := (integral_eq_zero_iff_of_nonneg_ae hw hv).mp hz
  have he' : (fun x => s.mass x * s.normal x ^ 2) =ᵐ[s.count] (fun _ => 0) := by
    filter_upwards [he] with x hx
    rw [sq, ← mul_assoc, show s.mass x * s.normal x = 0 from hx, zero_mul]
  simp [fullStress, integral_congr_ae he']

/-- An absorbing static wall with zero net particle transfer cannot support
positive scalar pressure whose trace is covered by full kinetic normal stress. -/
theorem no_positive_pressure_of_zero_net (ha : s.NoIncoming)
    (hv : Integrable s.normal s.count) (hz : (∫ x, s.normal x ∂s.count) = 0)
    {p : ℝ} (hp : 0 < p) (htrace : p ≤ s.fullStress) : False := by
  rw [s.absorbing_zero_net_stress ha hv hz] at htrace
  exact (not_lt_of_ge htrace) hp

end IncidentTrace

/-- A normally incident monoenergetic beam with count flux Γ attains equality. -/
theorem normal_beam_sharp (Γ m v : ℝ) :
    (m * Γ * v)^2 = 2 * (m * Γ) * (m * Γ * v^2 / 2) := by ring

/-- Equal opposing unit beams have zero signed flow but positive full stress.
They violate the no-incoming hypothesis used for the absorption obstruction. -/
theorem counterstreaming_fixture :
    (∫ v : ℝ, v ∂(Measure.dirac 1 + Measure.dirac (-1))) = 0 ∧
      (∫ v : ℝ, v^2 ∂(Measure.dirac 1 + Measure.dirac (-1))) = 2 := by
  constructor <;>
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac] <;> norm_num

end PlasmaLean.WallFluxPressure
