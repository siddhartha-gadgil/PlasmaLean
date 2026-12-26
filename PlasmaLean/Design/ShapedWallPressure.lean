/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallSize
public import PlasmaLean.Theory.Equilibrium.VacuumPressure
public import PlasmaLean.Theory.Contract.FinitePulse
public import PlasmaLean.Theory.Kinetic.NeutralEnergyProfile
public import PlasmaLean.Theory.Kinetic.MaxwellianIncidence
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Thermal inventory of a connected, constant-pressure plasma

For the prescribed harmonic field, static Ampère and force balance force uniform
scalar pressure. These consequences use the same thermal pressure in the pulse
and in the equilibrium. In SI units nonrelativistic thermal energy density is
three halves of pressure, even with separate species temperatures.
-/

public section
namespace PlasmaLean.Design.ShapedWallPressure

open MeasureTheory Set

/-- A thermal pressure attained at one core point fills the entire finite vessel
when force balance gives equality of pressure throughout the vessel. -/
theorem stored_energy_of_uniform_pressure {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {Ω : Set X} (hΩ : MeasurableSet Ω) (_hfinite : ν Ω ≠ ⊤) {p : X → ℝ} {core : X}
    (hconst : ∀ x ∈ Ω, p x = p core) :
    (∫ x in Ω, (3 / 2 : ℝ) * p x ∂ν) = 3 / 2 * p core * ν.real Ω := by
  rw [setIntegral_congr_fun hΩ (g := fun _ => 3 / 2 * p core)
    (fun x hx => by rw [hconst x hx]), setIntegral_const, smul_eq_mul, mul_comm (ν.real Ω)]

/-- At a one-metre reference radius the exact repeat bound and the nominal
pressure give a whole-device energy floor in joules, independent of the core volume. -/
theorem nominal_heat_floor {count : ℕ} {V p energy : ℝ}
    (hc : 1013916310 ≤ count) (hV : 2 * Real.pi ^ 2 * count ≤ V)
    (hp : 320435.3268 ≤ p) (heat : 3 / 2 * p * V ≤ energy) :
    9619700000000000 < energy := by
  have hcount : (1013916310 : ℝ) ≤ count := by exact_mod_cast hc
  have hpi := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 2
  have hv' : 2 * (3.141592 : ℝ) ^ 2 * 1013916310 ≤ V := by
    calc
      _ ≤ 2 * Real.pi ^ 2 * count := by gcongr
      _ ≤ V := hV
  have he := mul_le_mul_of_nonneg_left hv' (by norm_num : (0 : ℝ) ≤ 3 / 2 * 320435.3268)
  have hV0 : 0 ≤ V := (by norm_num : (0 : ℝ) ≤ 2 * (3.141592 : ℝ) ^ 2 * 1013916310).trans hv'
  have hp' := mul_le_mul_of_nonneg_right hp hV0
  linarith only [he, hp', heat]

/-- A pressure measured at just one point of the filled harmonic field suffices for
the whole-device energy floor. The finite Euclidean volume and coefficient-derived
repeat bound are inputs, and the integral is the nonrelativistic thermal inventory. -/
theorem nominal_vacuum_inventory {Ω : Set Fields.Space} {μ : ℝ} {B : Fields.Space → Fields.Space}
    {p : Fields.Space → ℝ} {core : Fields.Space} {count : ℕ}
    (hB : Vacuum.VacuumField Ω B) (hc : IsPreconnected Ω) (hcore : core ∈ Ω)
    (balance : VacuumPressure.BalanceOn μ B p Ω)
    (hfinite : volume Ω ≠ ⊤) (hN : 1013916310 ≤ count)
    (hV : 2 * Real.pi ^ 2 * count ≤ volume.real Ω) (hp : 320435.3268 ≤ p core) :
    9619700000000000 < ∫ x in Ω, (3 / 2 : ℝ) * p x := by
  apply nominal_heat_floor hN hV hp
  exact (stored_energy_of_uniform_pressure volume hB.isOpen.measurableSet hfinite
    (fun x hx => balance.pressure_eq_of_vacuum hB hc hx hcore)).symm.le

/-- For singly charged fuel with quasineutrality, p=n(Θe+Θi), with Θi the
density-weighted mean ion temperature. Equal pressure and a cold edge force a
minimum edge density. The temperatures may use any one common energy unit. -/
theorem edge_density_floor {coreDensity edgeDensity coreTemp edgeTemp cap : ℝ}
    (hEdge : 0 ≤ edgeDensity) (hCap : 0 < cap) (hTemp : edgeTemp ≤ cap)
    (hPressure : coreDensity * coreTemp = edgeDensity * edgeTemp) :
    coreDensity * coreTemp / cap ≤ edgeDensity :=
  (div_le_iff₀ hCap).2 (hPressure.trans_le (mul_le_mul_of_nonneg_left hTemp hEdge))

open Contract IsotropicWall

/-- On the actual pulse history, one populated species with a strictly cooler
specified edge rules out every output target under this two-point neutral energy
closure. The contract records keV, while pressure temperatures are energies in J. -/
theorem no_neutral_energy_pulse {spec : PulseSpec} {hist : PulseHistory spec.duration}
    (model : PulseSpecies → Species) (i : PulseSpecies) {a b r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) spec.coreRadius.val) (ht : t ∈ Icc 0 spec.duration)
    (contrast : (spec.edgeLimit i : ℝ) < (spec.temperatureFloor i r t).val)
    (ha : NeutralDTAt (model .deuterium) (model .tritium) (model .electron) a)
    (hb : NeutralDTAt (model .deuterium) (model .tritium) (model .electron) b)
    (hD : 0 ≤ (model .deuterium).charge) (hT : 0 ≤ (model .tritium).charge)
    (he : (model .electron).charge < 0) (hn : 0 < (model .electron).density a)
    (hi : 0 < (model i).density a)
    (hcore : (model i).AtTemperature a (Fusion.keV * ((hist.volume r).species i).temperature t))
    (hedge : (model i).AtTemperature b (Fusion.keV * ((hist.volume 1).species i).temperature t)) :
    ¬ FinitePulsePerformance spec hist := by
  apply not_performance_of_equal_temperature i hr ht contrast
  exact mul_left_cancel₀ (by norm_num [Fusion.keV] : Fusion.keV ≠ 0)
    (ha.species_temperature_eq hb hD hT he hn hi hcore hedge)

/-- The spatially uniform hot electron tag at nominal core density and temperature
intercepts over 5.25 TW/m² at launch if at most 1% of the initial pressure is
assigned to the cold tag. The input is the one-way Maxwellian kinetic flux in SI.
An elastically reflecting wall returns this energy to the plasma. -/
theorem nominal_hot_wall_incidence {β δ m flux : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ≤ 1 / 100) (hm : 0 < m) (hmass : m ≤ 9.11e-31)
    (incidence : 2 * ((1 - δ) * 160217.6634) *
      Real.sqrt (((1 - δ) * 1.602176634e-15 / (1 - β)) / (2 * Real.pi * m)) ≤ flux) :
    5.25e12 < flux := by
  have htemp : (0.99 : ℝ) * 1.602176634e-15 ≤ (1 - δ) * 1.602176634e-15 / (1 - β) := by
    apply (le_div_iff₀ (sub_pos.mpr hβ.2)).2
    linarith only [hδ, hβ.1]
  have hden := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hm.le
  have hsq : (16600000 : ℝ) ^ 2 ≤
      ((1 - δ) * 1.602176634e-15 / (1 - β)) / (2 * Real.pi * m) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [hden, hmass, htemp]
  have hspeed := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by norm_num)] at hspeed
  have hprod := mul_le_mul_of_nonneg_left hspeed
    (show 0 ≤ 2 * ((1 - δ) * 160217.6634) by linarith only [hδ])
  linarith only [hprod, incidence, hδ]

/-- A physical lower bound on gross wall incidence at any time in the specified
pulse excludes a smaller incident limit, including a 10 MW/m² operating point
when the semiclassical passive-wall bound of 51.2 MW/m² applies. -/
theorem no_pulse_of_wall_floor {spec : PulseSpec} {hist : PulseHistory spec.duration}
    {t lower : ℝ} (ht : t ∈ Icc 0 spec.duration)
    (cap : (spec.wallFluxLimit : ℝ) < lower) (trace : lower ≤ hist.wallHeatFlux t) :
    ¬ FinitePulsePerformance spec hist := by
  intro h
  exact (not_lt_of_ge (trace.trans (h.maintained.2.wall t ht).2.2)) cap

/-- The pulse checks the initial trace as well as the flat top. A cap below the
proved one-way incidence excludes the profile for any positive duration. -/
theorem no_pulse_of_initial_incident_flux {spec : PulseSpec} {hist : PulseHistory spec.duration}
    {flux : ℝ} (cap : (spec.wallFluxLimit : ℝ) < flux) (trace : flux ≤ hist.wallHeatFlux 0) :
    ¬ FinitePulsePerformance spec hist :=
  no_pulse_of_wall_floor ⟨le_rfl, spec.duration_pos.le⟩ cap trace

/-- The lower bound for the launch comes directly from the normalized electron
distribution and its one-way energy integral, for any choice of charge q. -/
theorem hot_electron_integral_floor {β δ m : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ≤ 1 / 100) (hm : 0 < m) (hmass : m ≤ 9.11e-31) (q : ℝ) :
    5.25e12 < (maxwellianSpecies ((1 - β) * 10 ^ 20)
      ((1 - δ) * 1.602176634e-15 / (1 - β)) m q hm).incident 0 :=
  nominal_hot_wall_incidence hβ hδ hm hmass
    (nominal_hot_maxwellian_incidence hβ hδ hm q).symm.le

/-- A tangential magnetic layer replacing the missing particle traction must
strengthen a 5 T inner field by over 52 mT under scalar total-pressure matching.
Electric traction, flow forces and external mechanical supports are separate
possibilities and are excluded by the stated balance equation. -/
theorem magnetic_layer_at_ten_megawatts {p wallStress Bout μ : ℝ}
    (hp : 320000 ≤ p) (stress : wallStress < 0.34 * p) (hμ : 1.25e-6 ≤ μ)
    (balance : 2 * μ * (p - wallStress) = Bout ^ 2 - 5 ^ 2) (hB : 0 ≤ Bout) :
    5.052 < Bout := by
  by_contra! upper
  have diff : 211200 < p - wallStress := by linarith only [hp, stress]
  have mag := mul_le_mul_of_nonneg_right hμ (show 0 ≤ p - wallStress by linarith only [diff])
  have bs := pow_le_pow_left₀ hB upper 2
  linarith only [balance, mag, diff, bs]

end PlasmaLean.Design.ShapedWallPressure
