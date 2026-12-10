/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.IsotropicWall
public import PlasmaLean.Theory.Equilibrium.VacuumPressure
import all PlasmaLean.Theory.Kinetic.IsotropicWall

/-!
# Cold-edge tests for energy-only D–T–electron populations

Each species has a single isotropic nonnegative spectrum on total energy, evaluated at two
potentials. Raising the potential reduces both ion densities and increases electron density.
The absolute change of charge in elementary-charge units therefore exactly measures the sum
of absolute changes of the three densities. A uniform thermal pressure then limits how cold
the edge can be at a given charge tolerance. The pressure comparison is a separate physical
hypothesis. Extra orbit invariants, separately populated components or additional species
require their own comparison. No assumption on screening length or pulse duration is used.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ShapedWallEdge

open MeasureTheory PlasmaLean.IsotropicWall

/-- Singly charged D–T ions and electrons using a common positive unit of charge. -/
structure Fuel where
  D : Species
  T : Species
  e : Species
  unitCharge : ℝ
  unit_pos : 0 < unitCharge
  charge_D : D.charge = unitCharge
  charge_T : T.charge = unitCharge
  charge_e : e.charge = -unitCharge

namespace Fuel

/-- Finite number moments of each of the three populations at one potential. -/
structure FiniteAt (a : Fuel) (φ : ℝ) : Prop where
  D : Integrable (a.D.speed φ) a.D.spectrum
  T : Integrable (a.T.speed φ) a.T.spectrum
  e : Integrable (a.e.speed φ) a.e.spectrum

/-- Total particle number per volume. -/
@[expose] def totalDensity (a : Fuel) (φ : ℝ) : ℝ :=
  a.D.density φ + a.T.density φ + a.e.density φ

/-- Net charge per volume in units of the positive elementary charge. -/
@[expose] def chargeNumber (a : Fuel) (φ : ℝ) : ℝ :=
  a.D.density φ + a.T.density φ - a.e.density φ

/-- Physical charge density, in C/m³ when using SI units. -/
@[expose] def chargeDensity (a : Fuel) (φ : ℝ) : ℝ := a.unitCharge * a.chargeNumber φ

/-- Sum of the three scalar thermal pressures. -/
@[expose] def thermalPressure (a : Fuel) (φ : ℝ) : ℝ :=
  a.D.pressure φ + a.T.pressure φ + a.e.pressure φ

/-- Opposite charge signs prescribe the direction of each species' density response. -/
theorem density_order (a : Fuel) {lo hi : ℝ} (hφ : lo ≤ hi)
    (hlo : a.FiniteAt lo) (hhi : a.FiniteAt hi) :
    a.D.density hi ≤ a.D.density lo ∧ a.T.density hi ≤ a.T.density lo ∧
      a.e.density lo ≤ a.e.density hi := by
  have h := mul_le_mul_of_nonneg_left hφ a.unit_pos.le
  refine ⟨a.D.density_of_lower_energy ?_ hhi.D hlo.D,
    a.T.density_of_lower_energy ?_ hhi.T hlo.T, a.e.density_of_lower_energy ?_ hlo.e hhi.e⟩
  · simpa only [a.charge_D] using h
  · simpa only [a.charge_T] using h
  · rw [a.charge_e]
    linarith only [h]

private theorem variation_ordered (a : Fuel) {lo hi : ℝ} (hφ : lo ≤ hi)
    (hlo : a.FiniteAt lo) (hhi : a.FiniteAt hi) :
    |a.D.density hi - a.D.density lo| + |a.T.density hi - a.T.density lo| +
      |a.e.density hi - a.e.density lo| = |a.chargeNumber hi - a.chargeNumber lo| := by
  obtain ⟨hd, ht, he⟩ := a.density_order hφ hlo hhi
  have hq : a.chargeNumber hi - a.chargeNumber lo ≤ 0 := by
    unfold chargeNumber
    linarith only [hd, ht, he]
  rw [abs_of_nonpos (sub_nonpos.mpr hd), abs_of_nonpos (sub_nonpos.mpr ht),
    abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonpos hq]
  unfold chargeNumber
  ring

/-- Exact species-density variation between any two potentials. Equal charge density at
two potentials forces each of the three species densities to be equal there. -/
theorem density_variation (a : Fuel) {core edge : ℝ}
    (hc : a.FiniteAt core) (hw : a.FiniteAt edge) :
    |a.D.density edge - a.D.density core| + |a.T.density edge - a.T.density core| +
      |a.e.density edge - a.e.density core| = |a.chargeNumber edge - a.chargeNumber core| := by
  rcases le_total core edge with h | h
  · exact a.variation_ordered h hc hw
  · simpa only [abs_sub_comm (a.D.density core) (a.D.density edge),
      abs_sub_comm (a.T.density core) (a.T.density edge),
      abs_sub_comm (a.e.density core) (a.e.density edge),
      abs_sub_comm (a.chargeNumber core) (a.chargeNumber edge)] using a.variation_ordered h hw hc

/-- Total edge density can exceed its core value by at most the change in charge number. -/
theorem totalDensity_edge_le (a : Fuel) {core edge : ℝ}
    (hc : a.FiniteAt core) (hw : a.FiniteAt edge) :
    a.totalDensity edge ≤ a.totalDensity core + |a.chargeNumber edge - a.chargeNumber core| := by
  rw [← a.density_variation hc hw]
  unfold totalDensity
  linarith only [le_abs_self (a.D.density edge - a.D.density core),
    le_abs_self (a.T.density edge - a.T.density core),
    le_abs_self (a.e.density edge - a.e.density core)]

/-- The physical charge difference divided by the elementary charge counts particles. -/
theorem charge_difference (a : Fuel) (core edge : ℝ) :
    |a.chargeDensity edge - a.chargeDensity core| / a.unitCharge =
      |a.chargeNumber edge - a.chargeNumber core| := by
  simp only [chargeDensity, ← mul_sub, abs_mul, abs_of_pos a.unit_pos]
  field_simp [a.unit_pos.ne']

private theorem density_nonneg (s : Species) (φ : ℝ) : 0 ≤ s.density φ := by
  unfold Species.density
  exact mul_nonneg (div_nonneg (by positivity) s.mass_pos.le)
    (integral_nonneg fun _ => Real.sqrt_nonneg _)

/-- Three kinetic temperatures bounded in the same energy units give an edge pressure cap.
For SI pressure and number density each temperature is k_B T in joules. -/
theorem pressure_le_of_temperatures (a : Fuel) {edge θD θT θe cap : ℝ}
    (hd : a.D.AtTemperature edge θD) (ht : a.T.AtTemperature edge θT)
    (he : a.e.AtTemperature edge θe) (bd : θD ≤ cap) (bt : θT ≤ cap) (be : θe ≤ cap) :
    a.thermalPressure edge ≤ cap * a.totalDensity edge := by
  unfold thermalPressure totalDensity
  rw [hd.pressure_eq, ht.pressure_eq, he.pressure_eq]
  linarith only [mul_le_mul_of_nonneg_left bd (density_nonneg a.D edge),
    mul_le_mul_of_nonneg_left bt (density_nonneg a.T edge),
    mul_le_mul_of_nonneg_left be (density_nonneg a.e edge)]

/-- A common pressure or any specified lower bound on edge pressure must fit the core
particle density plus the measured change in physical charge density. -/
theorem cold_edge_ceiling (a : Fuel) {core edge cap pressure : ℝ}
    (hc : a.FiniteAt core) (hw : a.FiniteAt edge) (hcap : 0 ≤ cap)
    (hpressure : pressure ≤ a.thermalPressure edge)
    (hedge : a.thermalPressure edge ≤ cap * a.totalDensity edge) :
    pressure ≤ cap * (a.totalDensity core +
      |a.chargeDensity edge - a.chargeDensity core| / a.unitCharge) := by
  rw [a.charge_difference]
  exact hpressure.trans <| hedge.trans <|
    mul_le_mul_of_nonneg_left (a.totalDensity_edge_le hc hw) hcap

/-- A charge tolerance relative to the local total density at each endpoint gives a
density ratio even if the two total densities are unknown and unequal. -/
theorem relative_density (a : Fuel) {core edge η : ℝ} (hc : a.FiniteAt core) (hw : a.FiniteAt edge)
    (hcore : |a.chargeNumber core| ≤ η * a.totalDensity core)
    (hedge : |a.chargeNumber edge| ≤ η * a.totalDensity edge) :
    (1 - η) * a.totalDensity edge ≤ (1 + η) * a.totalDensity core := by
  linarith only [a.totalDensity_edge_le hc hw,
    abs_sub (a.chargeNumber edge) (a.chargeNumber core), hcore, hedge]

/-- For a different field that can sustain pressure gradients, approximate neutrality
still bounds the allowed edge pressure relative to the core. No equality of fluid
pressures or smallness estimate for the electrostatic force is required here. -/
theorem pressure_drop_required (a : Fuel) {core edge η θcore cap : ℝ}
    (hc : a.FiniteAt core) (he : a.FiniteAt edge) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hθ : 0 ≤ θcore) (hcap : 0 ≤ cap)
    (cQ : |a.chargeNumber core| ≤ η * a.totalDensity core)
    (eQ : |a.chargeNumber edge| ≤ η * a.totalDensity edge)
    (cp : θcore * a.totalDensity core ≤ a.thermalPressure core)
    (ep : a.thermalPressure edge ≤ cap * a.totalDensity edge) :
    (1 - η) * θcore * a.thermalPressure edge ≤ (1 + η) * cap * a.thermalPressure core := by
  have h1 := mul_le_mul_of_nonneg_left ep (mul_nonneg (sub_nonneg.mpr hη.2) hθ)
  have h2 := mul_le_mul_of_nonneg_left (a.relative_density hc he cQ eQ) (mul_nonneg hθ hcap)
  have h3 := mul_le_mul_of_nonneg_left cp (mul_nonneg (by linarith [hη.1] : 0 ≤ 1 + η) hcap)
  linarith only [h1, h2, h3]

/-- A 100-fold temperature contrast at 1% charge tolerance requires the edge to
retain at most 101/9900 of the core pressure in this energy-only model. -/
theorem one_percent_pressure_ceiling {θ pc pe : ℝ} (hθ : 0 < θ)
    (h : (1 - 1 / 100) * (100 * θ) * pe ≤ (1 + 1 / 100) * θ * pc) :
    9900 * pe ≤ 101 * pc := by
  apply le_of_mul_le_mul_right (a := θ) _ hθ
  linarith only [h]

/-- The contrast of the core mean temperature and edge cap bounds the minimum charge
imbalance needed to maintain a common pressure. The tolerance is measured locally
relative to the total particle density, at both endpoints. -/
theorem relative_error_required (a : Fuel) {core edge θcore θedge η : ℝ}
    (hc : a.FiniteAt core) (hw : a.FiniteAt edge) (hη : η ≤ 1)
    (hpos : 0 < a.totalDensity core) (hcap : 0 ≤ θedge) (hsum : 0 < θcore + θedge)
    (hcore : |a.chargeNumber core| ≤ η * a.totalDensity core)
    (hedge : |a.chargeNumber edge| ≤ η * a.totalDensity edge)
    (hpressure : θcore * a.totalDensity core ≤ a.thermalPressure edge)
    (htemp : a.thermalPressure edge ≤ θedge * a.totalDensity edge) :
    (θcore - θedge) / (θcore + θedge) ≤ η := by
  have hden := mul_le_mul_of_nonneg_left (a.relative_density hc hw hcore hedge) hcap
  have hp := mul_le_mul_of_nonneg_left (hpressure.trans htemp) (sub_nonneg.mpr hη)
  apply (div_le_iff₀ hsum).2
  apply le_of_mul_le_mul_right (a := a.totalDensity core) _ hpos
  linarith only [hden, hp]

/-- At a 100-fold temperature contrast (10 keV core and 100 eV edge are one example)
the bound on the charge tolerance is 99/101. -/
theorem hundredfold_contrast {θcore θedge η : ℝ} (he : 0 < θedge) (hc : θcore = 100 * θedge)
    (h : (θcore - θedge) / (θcore + θedge) ≤ η) : 99 / 101 ≤ η := by
  subst θcore
  have hratio : (100 * θedge - θedge) / (100 * θedge + θedge) = 99 / 101 := by
    field_simp [he.ne']; ring
  rwa [← hratio]

/-- Compare two physical bulk points of the same static vacuum equilibrium. The
kinetic pressures are matched to that equilibrium at the points, and the edge cap
is imposed separately on the measured temperatures of all three species. -/
theorem contrast_on_vacuum_field (a : Fuel) {Ω : Set Fields.Space} {μ : ℝ}
    {B : Fields.Space → Fields.Space} {p : Fields.Space → ℝ} {x y : Fields.Space}
    (vac : Vacuum.VacuumField Ω B) (hc : IsPreconnected Ω)
    (balance : VacuumPressure.BalanceOn μ B p Ω) (hx : x ∈ Ω) (hy : y ∈ Ω)
    {core edge θcore cap θD θT θe η : ℝ} (fc : a.FiniteAt core) (fe : a.FiniteAt edge)
    (hcore : θcore * a.totalDensity core = p x) (hedge : a.thermalPressure edge = p y)
    (hD : a.D.AtTemperature edge θD) (hT : a.T.AtTemperature edge θT)
    (he : a.e.AtTemperature edge θe) (bD : θD ≤ cap) (bT : θT ≤ cap) (be : θe ≤ cap)
    (hη : η ≤ 1) (hn : 0 < a.totalDensity core) (hcap : 0 ≤ cap) (hsum : 0 < θcore + cap)
    (cQ : |a.chargeNumber core| ≤ η * a.totalDensity core)
    (eQ : |a.chargeNumber edge| ≤ η * a.totalDensity edge) :
    (θcore - cap) / (θcore + cap) ≤ η := by
  have hp := hcore.trans ((balance.pressure_eq_of_vacuum vac hc hx hy).trans hedge.symm)
  exact a.relative_error_required fc fe hη hn hcap hsum cQ eQ hp.le
    (a.pressure_le_of_temperatures hD hT he bD bT be)

end Fuel
end PlasmaLean.Design.ShapedWallEdge
