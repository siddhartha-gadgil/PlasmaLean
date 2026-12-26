/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WallMomentum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Incident wall power of isotropic total-energy distributions

For the nonrelativistic ansatz f(x,v) = F(m|v|²/2 + qφ(x)), use the same
nonnegative energy spectrum F(E) dE at the core and at every wall point.
At potential φ the accessible speed is s = √(2(E − qφ)₊/m). Spherical
integration gives number density (4π/m)∫s F dE and pressure (4π/3)∫s³ F dE.
The cosine integral on the incident hemisphere equals π. Substituting
dE = m|v| d|v| in its one-way kinetic-energy flux gives
(2π/m²)∫(E − qφ)₊² F dE = (π/2)∫s⁴ F dE. These radial formulas define the
observables here. The measure formulation also admits discrete energy spectra.

Lowering the potential energy increases this flux for every spectrum. At any
wall potential at least one of two opposite charge signs therefore retains its
core incidence. A core with p = nΘ supplies the sharp isotropic moment floor
(3nΘ/8)√(3Θ/m). The angular and energy substitution presuppose the full
isotropic velocity trace. A loss cone, additional orbit invariants, distinct
populations on disconnected orbits or an absorbing boundary that changes the
distribution require their own trace calculation. Deposited heat also depends
on energy returned by scattering or reemission. No orbit-transit time or
sustained-temperature assertion enters these pointwise incident-power bounds.

For singly charged, equimolar 10 keV D–T at electron density 10²⁰ m⁻³,
the nominal one-species floors are about 36.02 and 29.43 GW/m² for D and T,
and 4.364 TW/m² for the electron. At each potential either both ions or the
electron retain their core incidence. The theorem below certifies a conservative
65 GW/m² total using rational mass and temperature bounds. An exactly isotropic
trace also has zero mean velocity, an independent issue when charged particles
are required to carry the two opposing equilibrium sheet currents.
-/

public section

namespace PlasmaLean.IsotropicWall

open MeasureTheory

/-- One species with a global nonnegative measure on total particle energy. -/
structure Species where
  /-- Particle mass in kg. -/
  mass : ℝ
  /-- Positive physical particle mass. -/
  mass_pos : 0 < mass
  /-- Signed particle charge. -/
  charge : ℝ
  /-- For an ordinary phase-space density this measure is F(E) dE. -/
  spectrum : Measure ℝ

namespace Species

/-- Accessible kinetic energy at a given electrostatic potential. -/
@[expose] def kinetic (s : Species) (φ E : ℝ) : ℝ := max (E - s.charge * φ) 0

/-- The incidence cosine integrated over directions in one hemisphere. -/
theorem hemisphere_cosine :
    2 * Real.pi * (∫ θ in 0..Real.pi / 2, Real.sin θ * Real.cos θ) = Real.pi := by
  rw [integral_sin_mul_cos₁]
  simp only [Real.sin_pi_div_two, Real.sin_zero]
  ring

/-- Substituting total energy in the radial integrand gives the factor 2π/m².
The final factor m v is the speed-to-energy Jacobian. -/
theorem radial_flux_jacobian (s : Species) (φ v : ℝ) :
    Real.pi * s.mass / 2 * v ^ 5 =
      (2 * Real.pi / s.mass ^ 2) * s.kinetic φ (s.mass * v ^ 2 / 2 + s.charge * φ) ^ 2 *
      (s.mass * v) := by
  have h : 0 ≤ s.mass * v ^ 2 / 2 :=
    div_nonneg (mul_nonneg s.mass_pos.le (sq_nonneg v)) (by norm_num)
  rw [kinetic, add_sub_cancel_right, max_eq_left h]
  field_simp [s.mass_pos.ne']

/-- Nonrelativistic speed at a given accessible kinetic energy. -/
noncomputable def speed (s : Species) (φ E : ℝ) : ℝ :=
  Real.sqrt (2 * s.kinetic φ E / s.mass)

/-- Integrability of the one-way kinetic-energy flux kernel. -/
def FluxFinite (s : Species) (φ : ℝ) : Prop :=
  Integrable (fun E => s.kinetic φ E ^ 2) s.spectrum

/-- Number density obtained by radial integration of the energy spectrum. -/
noncomputable def density (s : Species) (φ : ℝ) : ℝ :=
  (4 * Real.pi / s.mass) * ∫ E, s.speed φ E ∂s.spectrum

/-- Scalar kinetic pressure, one third of the isotropic momentum-flux trace. -/
noncomputable def pressure (s : Species) (φ : ℝ) : ℝ :=
  (4 * Real.pi / 3) * ∫ E, s.speed φ E ^ 3 ∂s.spectrum

/-- One-way incident kinetic power per unit area, in W/m² for SI inputs. -/
noncomputable def incident (s : Species) (φ : ℝ) : ℝ :=
  (2 * Real.pi / s.mass ^ 2) * ∫ E, s.kinetic φ E ^ 2 ∂s.spectrum

/-- Finite radial moments of a core at the prescribed pressure temperature Θ. -/
structure AtTemperature (s : Species) (φ Θ : ℝ) : Prop where
  /-- The number-density moment exists. -/
  one : Integrable (s.speed φ) s.spectrum
  /-- The pressure moment exists. -/
  three : Integrable (fun E => s.speed φ E ^ 3) s.spectrum
  /-- The one-way energy-flux moment exists. -/
  flux : s.FluxFinite φ
  /-- The kinetic temperature uses energy units. -/
  pressure_eq : s.pressure φ = s.density φ * Θ

/-- The local flux kernel is nonnegative, with no monotonicity assumption on F. -/
theorem incident_nonneg (s : Species) (φ : ℝ) : 0 ≤ s.incident φ := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

/-- A lower potential energy increases the incident flux of this species. -/
theorem incident_of_lower_energy (s : Species) {core wall : ℝ}
    (h : s.charge * wall ≤ s.charge * core)
    (hc : s.FluxFinite core) (hw : s.FluxFinite wall) :
    s.incident core ≤ s.incident wall := by
  apply mul_le_mul_of_nonneg_left (integral_mono hc hw ?_) (by positivity)
  intro E
  have hkin : s.kinetic core E ≤ s.kinetic wall E :=
    max_le_max_right 0 (sub_le_sub_left h E)
  exact pow_le_pow_left₀ (le_max_right _ _) hkin 2

/-- A lowered potential-energy threshold also preserves or increases number density. -/
theorem density_of_lower_energy (s : Species) {core wall : ℝ}
    (h : s.charge * wall ≤ s.charge * core)
    (hc : Integrable (s.speed core) s.spectrum) (hw : Integrable (s.speed wall) s.spectrum) :
    s.density core ≤ s.density wall := by
  apply mul_le_mul_of_nonneg_left (integral_mono hc hw ?_)
    (div_nonneg (by positivity) s.mass_pos.le)
  intro E
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ s.mass_pos.le
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left h E)) (by norm_num)

/-- Fourth speed power expressed as a square of the accessible kinetic energy. -/
theorem speed_fourth (s : Species) (φ E : ℝ) :
    s.speed φ E ^ 4 = (4 / s.mass ^ 2) * s.kinetic φ E ^ 2 := by
  have hs := Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
    s.mass_pos.le : 0 ≤ 2 * s.kinetic φ E / s.mass)
  calc
    s.speed φ E ^ 4 = ((Real.sqrt (2 * s.kinetic φ E / s.mass)) ^ 2) ^ 2 := by
      unfold speed
      ring
    _ = _ := by rw [hs]; ring

/-- The fourth speed moment has the same kinetic-energy normalization as the flux. -/
theorem incident_eq_fourth (s : Species) (φ : ℝ) :
    s.incident φ = (Real.pi / 2) * ∫ E, s.speed φ E ^ 4 ∂s.spectrum := by
  simp_rw [speed_fourth]
  rw [integral_const_mul]
  unfold incident
  ring

/-- A lower bound on core flux from isotropic number density and kinetic temperature.
The support polynomial vanishes for a single accessible speed. -/
theorem core_moment_floor (s : Species) {φ Θ : ℝ} (hΘ : 0 ≤ Θ)
    (h : s.AtTemperature φ Θ) :
    3 * s.density φ * Θ / 8 * Real.sqrt (3 * Θ / s.mass) ≤ s.incident φ := by
  let c := Real.sqrt (3 * Θ / s.mass)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcs : c ^ 2 * s.mass = 3 * Θ :=
    (eq_div_iff s.mass_pos.ne').mp
      (Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hΘ) s.mass_pos.le))
  have hfourth : Integrable (fun E => s.speed φ E ^ 4) s.spectrum := by
    simp_rw [speed_fourth]
    exact h.flux.const_mul (4 / s.mass ^ 2)
  have hsupp := integral_mono
    ((h.three.const_mul (3 * c)).sub (h.one.const_mul (c ^ 3)))
    (hfourth.const_mul 2) (fun E => by
      have hv : 0 ≤ s.speed φ E := Real.sqrt_nonneg _
      dsimp only [Pi.sub_apply]
      nlinarith only [mul_nonneg (mul_nonneg hv (sq_nonneg (s.speed φ E - c)))
        (show 0 ≤ 2 * s.speed φ E + c by linarith)])
  simp only [Pi.sub_apply, integral_sub (h.three.const_mul (3 * c)) (h.one.const_mul (c ^ 3)),
    integral_const_mul] at hsupp
  have hn : s.mass * s.density φ = 4 * Real.pi * ∫ E, s.speed φ E ∂s.spectrum := by
    unfold density
    field_simp [s.mass_pos.ne']
  have hp := h.pressure_eq
  unfold pressure at hp
  rw [incident_eq_fourth]
  change 3 * s.density φ * Θ / 8 * c ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hsupp Real.pi_pos.le,
    congrArg (fun x : ℝ => 9 * c * x) hp,
    congrArg (fun x : ℝ => c ^ 3 * x) hn,
    congrArg (fun x : ℝ => s.density φ * c * x) hcs]

/-- At every wall potential one of two opposite signs has at least its core flux. -/
theorem opposite_signs (ion electron : Species) {core wall : ℝ}
    (hi : 0 ≤ ion.charge) (he : electron.charge ≤ 0)
    (hic : ion.FluxFinite core) (hiw : ion.FluxFinite wall)
    (hec : electron.FluxFinite core) (hew : electron.FluxFinite wall) :
    ion.incident core ≤ ion.incident wall ∨ electron.incident core ≤ electron.incident wall := by
  rcases le_total wall core with h | h
  · exact Or.inl (ion.incident_of_lower_energy (mul_le_mul_of_nonneg_left h hi) hic hiw)
  · exact Or.inr (electron.incident_of_lower_energy (mul_le_mul_of_nonpos_left h he) hec hew)

/-- Positive populations of both signs in the core exclude a vacuum point at
any other potential if the same isotropic spectra are used there. -/
theorem no_empty_gap (ion electron : Species) {core gap : ℝ}
    (hi : 0 ≤ ion.charge) (he : electron.charge ≤ 0)
    (hic : Integrable (ion.speed core) ion.spectrum)
    (hig : Integrable (ion.speed gap) ion.spectrum)
    (hec : Integrable (electron.speed core) electron.spectrum)
    (heg : Integrable (electron.speed gap) electron.spectrum)
    (pi : 0 < ion.density core) (pe : 0 < electron.density core) :
    0 < ion.density gap ∨ 0 < electron.density gap := by
  rcases le_total gap core with h | h
  · exact Or.inl (pi.trans_le (ion.density_of_lower_energy
      (mul_le_mul_of_nonneg_left h hi) hic hig))
  · exact Or.inr (pe.trans_le (electron.density_of_lower_energy
      (mul_le_mul_of_nonpos_left h he) hec heg))

/-- A common lower floor for both signs is also a floor for their total wall incidence. -/
theorem total_wall_floor (ion electron : Species) {core wall bound : ℝ}
    (hi : 0 ≤ ion.charge) (he : electron.charge ≤ 0)
    (hic : ion.FluxFinite core) (hiw : ion.FluxFinite wall)
    (hec : electron.FluxFinite core) (hew : electron.FluxFinite wall)
    (bi : bound ≤ ion.incident core) (be : bound ≤ electron.incident core) :
    bound ≤ ion.incident wall + electron.incident wall := by
  rcases opposite_signs ion electron hi he hic hiw hec hew with h | h
  · linarith only [bi, h, electron.incident_nonneg wall]
  · linarith only [be, h, ion.incident_nonneg wall]

/-- Data cuts in SI units can be checked by squared speeds instead of numerical roots. -/
theorem core_floor_of_bounds (s : Species) {φ Θ nMin θMin vMin : ℝ}
    (h : s.AtTemperature φ Θ) (hn0 : 0 ≤ nMin) (ht0 : 0 ≤ θMin)
    (hn : nMin ≤ s.density φ) (ht : θMin ≤ Θ) (hv : vMin ^ 2 * s.mass ≤ 3 * θMin) :
    3 * nMin * θMin / 8 * vMin ≤ s.incident φ := by
  have hw : vMin ≤ Real.sqrt (3 * Θ / s.mass) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ s.mass_pos).mpr (by linarith only [hv, ht]))
  have hfac : 3 * nMin * θMin / 8 ≤ 3 * s.density φ * Θ / 8 := by
    have hd := hn0.trans hn
    gcongr
  calc
    _ ≤ (3 * nMin * θMin / 8) * Real.sqrt (3 * Θ / s.mass) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ 3 * s.density φ * Θ / 8 * Real.sqrt (3 * Θ / s.mass) :=
      mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)
    _ ≤ _ := s.core_moment_floor (ht0.trans ht) h

/-- At the 10 keV equimolar D–T reference, gross incidence exceeds 65 GW/m² at
every wall potential. Conservative SI inputs cover both ion masses and the electron mass.
All three species use their own global spectra. -/
theorem nominal_dt_wall (D T e : Species) {core wall Θ : ℝ}
    (hD : D.AtTemperature core Θ) (hT : T.AtTemperature core Θ)
    (he : e.AtTemperature core Θ)
    (wD : D.FluxFinite wall) (wT : T.FluxFinite wall) (we : e.FluxFinite wall)
    (qD : 0 ≤ D.charge) (qT : 0 ≤ T.charge) (qe : e.charge ≤ 0)
    (mD : D.mass ≤ 335 / 10 ^ 29) (mT : T.mass ≤ 501 / 10 ^ 29)
    (me : e.mass ≤ 912 / 10 ^ 33)
    (nD : 5 * 10 ^ 19 ≤ D.density core) (nT : 5 * 10 ^ 19 ≤ T.density core)
    (ne : 10 ^ 20 ≤ e.density core) (ht : 16 / 10 ^ 16 ≤ Θ) :
    65 * 10 ^ 9 < D.incident wall + T.incident wall + e.incident wall := by
  have bD := D.core_floor_of_bounds hD (by norm_num) (by norm_num) nD ht
    (vMin := 1190000) (by linarith only [mD])
  have bT := T.core_floor_of_bounds hT (by norm_num) (by norm_num) nT ht
    (vMin := 978000) (by linarith only [mT])
  have be := e.core_floor_of_bounds he (by norm_num) (by norm_num) ne ht
    (vMin := 72000000) (by linarith only [me])
  rcases le_total wall core with h | h
  · have d := D.incident_of_lower_energy (mul_le_mul_of_nonneg_left h qD) hD.flux wD
    have t := T.incident_of_lower_energy (mul_le_mul_of_nonneg_left h qT) hT.flux wT
    linarith only [bD, bT, d, t, e.incident_nonneg wall]
  · have el := e.incident_of_lower_energy (mul_le_mul_of_nonpos_left h qe) he.flux we
    linarith only [be, el, D.incident_nonneg wall, T.incident_nonneg wall]

/-- An energy cutoff can remove every incident particle of a single charge sign. -/
theorem incident_zero_of_cutoff (s : Species) (φ : ℝ)
    (h : ∀ᵐ E ∂s.spectrum, E ≤ s.charge * φ) : s.incident φ = 0 := by
  have hzero : (fun E => s.kinetic φ E ^ 2) =ᵐ[s.spectrum] (fun _ => (0 : ℝ)) :=
    h.mono fun E hE => by simp [kinetic, max_eq_right (sub_nonpos.mpr hE)]
  simp only [incident, integral_congr_ae hzero, integral_zero, mul_zero]

/-- With a ten-megawatt-per-square-metre deposition cap, the nominal floor
allows less than one part in 6500 of the incident power to be retained. -/
theorem retained_fraction_for_cap {incoming net retained : ℝ}
    (h : 65 * 10 ^ 9 < incoming) (hnet : retained * incoming ≤ net)
    (hcap : net ≤ 10 * 10 ^ 6) : retained < 1 / 6500 := by
  by_contra! hhigh
  have hi : 0 ≤ incoming := by linarith
  linarith only [mul_le_mul_of_nonneg_right hhigh hi, h, hnet, hcap]

/-- Two populated energy shells show that raising a single species' barrier can
strictly reduce its incident flux, while particles on the outer shell remain accessible. -/
theorem two_shell_fixture (s : Species) (hm : s.mass = 1) (hq : s.charge = 1)
    (hμ : s.spectrum = Measure.dirac 1 + Measure.dirac 3) :
    s.incident 0 = 20 * Real.pi ∧ s.incident 1 = 8 * Real.pi := by
  constructor <;>
    rw [incident, hμ, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac] <;>
    norm_num [kinetic, hm, hq] <;> ring

end Species
end PlasmaLean.IsotropicWall
