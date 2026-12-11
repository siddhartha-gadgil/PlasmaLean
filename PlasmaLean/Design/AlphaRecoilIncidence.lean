/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CurvedBeltMomentum
public import PlasmaLean.Design.ProtectedPulsePerformance
public import PlasmaLean.Theory.Contract.FinitePulse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Material incidence from D–T births that supply normal recoil

The signed collar balance is normalized by material area. Only births
with an outward component of the mean neutron momentum are counted.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AlphaRecoilIncidence

open Set MeasureTheory

/-- The 200 keV cut is on classical momentum-energy for each parent.
Momenta in this result are in MeV/c. -/
theorem parent_momentum {d t pair : ℝ} (deuteron : d ^ 2 ≤ 2 * 1876 * 0.2)
    (triton : t ^ 2 ≤ 2 * 2809 * 0.2) (sum : pair ≤ d + t) : pair < 61 := by
  have hd : d < 27.4 := by nlinarith
  have ht : t < 33.6 := by nlinarith
  linarith

/-- After conditional angular averaging the two projected momenta are
the respective CM energies times the same boost component. -/
theorem neutron_share {total neutron boost pair mean : ℝ} (mass : 0 < total)
    (parents : pair = total * boost) (daughter : mean = neutron * boost) :
    mean = neutron / total * pair := by
  rw [parents, daughter]
  field_simp

/-- Signed sources with inward neutron momentum can be dropped before
counting the outgoing alpha cone. -/
theorem discard_nonpositive {χ impulse bound : ℝ} (lo : 0 ≤ χ) (hi : χ ≤ 1)
    (ceiling : impulse ≤ bound) :
    χ * impulse ≤ if 0 < impulse then bound else 0 := by
  split_ifs with sign
  · exact (mul_le_of_le_one_left sign.le hi).trans ceiling
  · exact mul_nonpos_of_nonneg_of_nonpos lo (le_of_not_gt sign)

/-- The angular mean of the CM neutron four-vector boosts as its energy
fraction of the pair four-momentum. Its projected SI magnitude is tiny. -/
theorem recoil_cap {momentum : ℝ} (boost : momentum ≤ 955 / 4680 * 61 * 5.345e-22) :
    momentum < 6.7e-21 := by linarith

/-- The anisotropic spatial part of the boost is the identity plus a
small correction. The boost translation points outward for a positive
signed recoil event. -/
theorem outward_cone {normal stretch translation : ℝ} (angle : 0.02 * 160 ≤ normal)
    (distort : -(0.00012 * 165) ≤ stretch) (positive : 0 ≤ translation) :
    3.18 < normal + stretch + translation := by linarith

/-- On the outward cone azimuthal integration leaves a nonnegative dipole
term, so the mean kinetic energy exceeds 3.42 MeV. -/
theorem cone_energy {base kinetic drift : ℝ} (rest : 160 ^ 2 / 7478 < base)
    (dir : 0 ≤ drift) (boost : base + drift ≤ kinetic) : 3.42 < kinetic := by linarith

/-- The sphere has uniform cosine; the cap has mass 0.49 and its unnormalized
mean normal component is positive. -/
theorem angular_cap :
    (∫ _z in (0.02 : ℝ)..1, (1 / 2 : ℝ)) = 0.49 ∧
    (∫ z in (0.02 : ℝ)..1, z / 2) = 0.2499 := by
  constructor
  · norm_num [intervalIntegral.integral_const]
  · simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num

/-- At birth the selected direction has positive speed toward the material
as measured by the gradient of the true signed distance. -/
theorem normal_speed {speed : ℝ} (estimate : 299792458 * 3.18 / 3750 ≤ speed) :
    254000 < speed := by linarith

/-- Curvature and the Lorentz force have far too little flight time to
reverse the selected normal velocity on a ten-femtosecond segment. -/
theorem transverse_flight {elapsed speed : ℝ} (gate : elapsed ≤ 1e-14)
    (flight : 254000 - 1.7e17 * elapsed ≤ speed) : 252000 < speed := by linarith

/-- Failure to hit the wall by the flight horizon contradicts the
positive normal displacement. Length is in metres. -/
theorem first_hit {depth endDepth : ℝ} (layer : depth ≤ 1.7e-9)
    (travel : 252000 * 1e-14 ≤ depth - endDepth) : endDepth < 0 := by linarith

/-- Unit loss frequency has ample first-flight survival. -/
theorem unit_survival {dose : ℝ} (loss : dose ≤ 1e-14) :
    0.999 < Real.exp (-dose) := by linarith only [loss, Real.add_one_le_exp (-dose)]

/-- With the same area normalization, discarding births with nonpositive
recoil and dropping the [0,1] cutoff gives an upper bound on impulse. -/
theorem positive_births {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (signed positiveCount : X → ℝ)
    (hs : Integrable signed μ) (hc : Integrable positiveCount μ)
    (pointwise : ∀ᵐ x ∂μ, signed x ≤ 6.7e-21 * positiveCount x) :
    (∫ x, signed x ∂μ) ≤ 6.7e-21 * ∫ x, positiveCount x ∂μ := by
  simpa only [integral_const_mul] using integral_mono_ae hs (hc.const_mul _) pointwise

/-- A first-hit heat measurement and the signed collar impulse refer
to exactly the same positive-recoil birth count per unit area. -/
theorem recoil_energy_floor {count impulse heat : ℝ} (required : 0.00014 < impulse)
    (recoil : impulse ≤ 6.7e-21 * count)
    (firstHits : 0.999 * 0.49 * 3.42 * 1.602176634e-13 * count ≤ heat) :
    5604 < heat := by linarith

/-- Under the operating cap a surviving alpha population with the nominal
flight survival puts a numerical floor on all other inward force channels. -/
theorem other_impulse_needed {count nuclear other heat : ℝ}
    (required : 0.00014 < nuclear + other) (recoil : nuclear ≤ 6.7e-21 * count)
    (firstHits : 0.999 * 0.49 * 3.42 * 1.602176634e-13 * count ≤ heat)
    (budget : heat ≤ 900) : 0.0001175 < other := by linarith

/-- A uniform surviving fraction of 16.1% already excludes recoil as
the sole source, under the remaining electron and wall premises. -/
theorem minimum_survival_excludes {count impulse heat : ℝ}
    (required : 0.00014 < impulse) (recoil : impulse ≤ 6.7e-21 * count)
    (firstHits : 0.161 * 0.49 * 3.42 * 1.602176634e-13 * count ≤ heat) : 900 < heat := by
  linarith

/-- The actual 1.5 s N285 operating point permits at most 900 J/m²
of integrated peak incident heat. -/
theorem wall_contract_budget {V : NNReal} {h : Contract.PulseHistory 1.5}
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5)
    (met : Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h) :
    (∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t) ≤ 900 := by
  have hcap (t : ℝ) (ht : t ∈ Icc 0 1.5) : h.wallHeatFlux t ≤ 600 :=
    ((met.maintained.2.wall t ht).2).2
  have cmp := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1.5)
    meas (intervalIntegrable_const (c := (600 : ℝ))) hcap
  norm_num [intervalIntegral.integral_const] at cmp
  norm_num
  exact cmp

/-- A maintained curved belt cannot draw its entire signed normal source
from isotropic D–T recoil while the actual pulse meets its operating limits.
The balance is used only up to ten femtoseconds before gate closure. -/
theorem no_operating_pulse {V : NNReal} {h : Contract.PulseHistory 1.5}
    {duration change impulse count heat : ℝ}
    (postFlight : 1.5 - 8 / 10 ^ 12 - 10 / 10 ^ 15 ≤ duration)
    (balance : 0.00012 * duration ≤ change + impulse)
    (capacity : change ≤ 2 * 11000 * 1.001 * (1.7 / 10 ^ 9))
    (recoil : impulse ≤ 6.7e-21 * count)
    (firstHits : 0.999 * 0.49 * 3.42 * 1.602176634e-13 * count ≤ heat)
    (readout : heat ≤ ∫ t in (0 : ℝ)..1.5, h.wallHeatFlux t)
    (meas : IntervalIntegrable h.wallHeatFlux volume 0 1.5) :
    ¬ Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h := by
  intro met
  have required := CurvedBeltMomentum.gate_source_floor postFlight balance capacity
  linarith only [recoil_energy_floor required recoil firstHits, readout,
    wall_contract_budget meas met]

end PlasmaLean.Design.AlphaRecoilIncidence
