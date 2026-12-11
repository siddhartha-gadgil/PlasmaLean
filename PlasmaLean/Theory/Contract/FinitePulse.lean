/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.PulseBudget
public import PlasmaLean.Theory.Contract.PulseGain
public import PlasmaLean.Kernel.Fusion
public import PlasmaLean.Bridge.Contracts

/-!
# Finite-pulse thermal transport on a common equilibrium

The specification is chosen before the transport solution. A history describes a fixed family of
nested control volumes, indexed by normalized radius from axis 0 to boundary 1. Outward fluxes
are signed, surface-integrated rates. Each cumulative quantity uses the actual time integral.
The neoclassical allowance is the remaining energy or particle inventory after other channels.

The model relating these histories to an equilibrium is supplied in `withFinitePulse`. It must
identify the geometry, profiles, D–T reactivity and electric-field closure, including relevant
collisional, turbulent, impurity and exhaust physics. The ledger proves consequences of their
fluxes. See N-221 for the kinetic regimes and the definitions of deposited heat and pulse gain.
-/

public section
noncomputable section

namespace PlasmaLean.Contract

open Set MeasureTheory
open scoped NNReal

/-- Populations tracked separately for a thermal D–T pulse. Additional species contribute to the
other-species heat flux, charge flux and the supplied composition model. -/
inductive PulseSpecies where
  | deuterium | tritium | electron

/-- Sum of contributions from the D, T and electron populations. -/
@[expose] def PulseSpecies.sum (f : PulseSpecies → ℝ) : ℝ :=
  f .deuterium + f .tritium + f .electron

/-- One D and one T ion are consumed per D–T reaction. Its electrons remain in the plasma. -/
@[expose] def PulseSpecies.burned (i : PulseSpecies) (released : ℝ) : ℝ :=
  match i with
  | .deuterium | .tritium => released / Fusion.fusionEnergy
  | .electron => 0

/-- Predeclared pulse targets and machine limits. Temperatures are in keV, densities in m⁻³,
stored energy in J, powers in W, particle rates in s⁻¹ and peak incident heat flux in W/m². -/
structure PulseSpec where
  /-- Flat-top duration in seconds. -/
  duration : ℝ
  duration_pos : 0 < duration
  /-- Outer radius of the core whose pointwise profiles must be maintained. -/
  coreRadius : Ioc (0 : ℝ) 1
  /-- Minimum temperature by species, radius and time. -/
  temperatureFloor : PulseSpecies → ℝ → ℝ → Ioi (0 : ℝ)
  /-- Minimum density by species, radius and time. -/
  densityFloor : PulseSpecies → ℝ → ℝ → Ioi (0 : ℝ)
  /-- Minimum thermal energy inside each radius, by time. -/
  energyFloor : ℝ → ℝ → ℝ≥0
  /-- Minimum number of particles inside each radius, by time. -/
  inventoryFloor : PulseSpecies → ℝ → ℝ → ℝ≥0
  /-- Maximum absorbed auxiliary power for the whole device. -/
  auxLimit : ℝ → ℝ≥0
  /-- Maximum whole-device external particle deposition rate, by species. -/
  fuelingLimit : PulseSpecies → ℝ → ℝ≥0
  /-- Upper bounds on species edge temperatures, in keV. -/
  edgeLimit : PulseSpecies → ℝ≥0
  /-- Maximum material temperature (K) and surface heat flux throughout operation. -/
  wallTempLimit : ℝ≥0
  wallFluxLimit : ℝ≥0
  /-- Fast-alpha energy available at the start of the flat top, in J. -/
  initialFastEnergy : ℝ≥0
  /-- Required outcome of this operating point. -/
  goal : PulseGoal

/-- Profiles, particle sources and outward fluxes for one species and one control volume. -/
structure PulseSpeciesHistory (T : ℝ) where
  density : ℝ → ℝ
  temperature : ℝ → ℝ
  /-- Measured or modeled particle count inside the surface. -/
  inventory : ℝ → ℝ
  /-- External fueling deposited in the volume. -/
  fueling : PulseRate T
  /-- Other signed internal sources, excluding external fueling and D–T consumption. -/
  otherSource : PulseRate T
  neoParticles : PulseRate T
  /-- Remaining net outward particle transport, including turbulent and classical flux. -/
  otherParticles : PulseRate T
  /-- Outward neoclassical energy flux, including convective energy under the model convention. -/
  neoHeat : PulseRate T
  turbulentHeat : PulseRate T

/-- Net outward particle rate at a given time, in particles per second. -/
@[expose] def PulseSpeciesHistory.outwardRate {T : ℝ} (h : PulseSpeciesHistory T) (t : ℝ) : ℝ :=
  h.neoParticles.rate t + h.otherParticles.rate t

/-- Supplied heat and particle histories at one radius. Energy channels use disjoint accounting. -/
structure PulseVolume (T : ℝ) where
  species : PulseSpecies → PulseSpeciesHistory T
  /-- Actual stored thermal energy (J), excluding the fast-alpha reservoir. -/
  energy : ℝ → ℝ
  /-- D–T fusion energy released inside this radius per second (alpha plus neutron energy). -/
  fusion : PulseRate T
  aux : PulseRate T
  /-- Alpha heat actually deposited in the thermal volume, in W. -/
  alphaDep : PulseRate T
  radiation : PulseRate T
  /-- Remaining net losses, including other species, classical heat transport and work. -/
  otherLoss : PulseRate T

/-- Optional slow-time ambipolarity closure. Extra species and imposed currents are supplied
in elementary charges per second with outward positive. Flux balance alone places no heat bound. -/
@[expose] def PulseVolume.AmbipolarAt {T : ℝ} (v : PulseVolume T) (extraChargeRate t : ℝ) : Prop :=
  (v.species .deuterium).outwardRate t + (v.species .tritium).outwardRate t + extraChargeRate =
    (v.species .electron).outwardRate t

/-- Cumulative outward neoclassical energy of the tracked thermal ions and electrons. -/
@[expose] def PulseVolume.neoEnergy {T : ℝ} (v : PulseVolume T) (t : ℝ) : ℝ :=
  PulseSpecies.sum fun i => (v.species i).neoHeat.total t

/-- Integrated heating less radiation, turbulent heat and the other specified losses (J). -/
@[expose] def PulseVolume.remainingHeat {T : ℝ} (v : PulseVolume T) (t : ℝ) : ℝ :=
  v.aux.total t + v.alphaDep.total t - v.radiation.total t -
    PulseSpecies.sum (fun i => (v.species i).turbulentHeat.total t) - v.otherLoss.total t

/-- Integrated sources less non-neoclassical outward number flux. -/
@[expose] def PulseVolume.remainingParticles {T : ℝ} (v : PulseVolume T)
    (i : PulseSpecies) (t : ℝ) : ℝ :=
  let p := v.species i
  p.fueling.total t + p.otherSource.total t - i.burned (v.fusion.total t) - p.otherParticles.total t

/-- Whole-device history. The electric field and all rates belong to the same transport solution.
The electric ledger covers the full cycle including startup, dwell and returned storage. -/
structure PulseHistory (T : ℝ) where
  volume : ℝ → PulseVolume T
  /-- Radial electric field in V/m used to produce the fluxes. -/
  radialElectricField : ℝ → ℝ → ℝ
  /-- Absorbed startup energy, excluded from the flat-top auxiliary channel. -/
  startupAbsorbed : ℝ≥0
  grossCycleElectric : ℝ≥0
  drawnCycleElectric : ℝ≥0
  /-- Peak material temperature in K and peak incident heat flux in W/m². -/
  wallTemperature : ℝ → ℝ
  wallHeatFlux : ℝ → ℝ

/-- Whole-device fusion power uses the reaction history of the boundary fuel inventory. -/
@[expose] def PulseHistory.fusion {T : ℝ} (h : PulseHistory T) : PulseRate T :=
  (h.volume 1).fusion

/-- Operational C2. Species number and total thermal energy obey balance on every prefix in
every positive-radius control volume. Each neoclassical contribution fits its residual allowance.
Both outward loss and inward pinch are permitted. -/
structure FinitePulseTransport (s : PulseSpec) (h : PulseHistory s.duration) : Prop where
  energyBalance : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
      (h.volume r).neoEnergy t
  particlesBalance : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
    let p := (h.volume r).species i
    p.inventory t = p.inventory 0 + (h.volume r).remainingParticles i t - p.neoParticles.total t
  heatBudget : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (h.volume r).neoEnergy t ≤ (h.volume r).energy 0 - s.energyFloor r t +
      (h.volume r).remainingHeat t
  particleBudget : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
    let p := (h.volume r).species i
    p.neoParticles.total t ≤ p.inventory 0 - s.inventoryFloor i r t +
      (h.volume r).remainingParticles i t

/-- Each radial volume maintains its stored energy floor throughout the pulse. -/
theorem FinitePulseTransport.energy_ge {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h) {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Icc 0 s.duration) : (s.energyFloor r t : ℝ) ≤ (h.volume r).energy t := by
  linarith [c.energyBalance r hr t ht, c.heatBudget r hr t ht]

/-- Each population separately retains the necessary inventory even with ongoing replacement. -/
theorem FinitePulseTransport.inventory_ge {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulseTransport s h) {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Icc 0 s.duration) (i : PulseSpecies) :
    (s.inventoryFloor i r t : ℝ) ≤ ((h.volume r).species i).inventory t := by
  have bal := c.particlesBalance r hr t ht i
  have lim := c.particleBudget r hr t ht i
  dsimp only at bal lim
  linarith

/-- A bound on energy or number density transfers the reference volume's reserve to
the perturbed integral. For a moving volume, the actual density includes the Jacobian
of the pullback. The allowable integral error shrinks with the volume near the axis. -/
theorem volume_floor_of_density_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (reference actual : X → ℝ)
    (href : Integrable reference μ) (hact : Integrable actual μ) {floor error : ℝ}
    (herror : ∀ᵐ x ∂μ, reference x - error ≤ actual x)
    (hreserve : floor + μ.real Set.univ * error ≤ ∫ x, reference x ∂μ) :
    floor ≤ ∫ x, actual x ∂μ := by
  have h := integral_mono_ae (href.sub (integrable_const error)) hact herror
  simp only [Pi.sub_apply, integral_sub href (integrable_const error), integral_const,
    smul_eq_mul] at h
  linarith only [h, hreserve]

/-- Convert weak transport of two bounded smooth probes into a sharp control-volume
inventory bound. The layer errors are measured in the initial state only. This allows
cold particles to develop a rough density at later times. For Lipschitz cutoffs of
width h the drift error typically scales as 1/h times the weak displacement bound. -/
theorem inventory_error_of_cutoffs {X : Type*} [MeasurableSpace X] (μ₀ μ : Measure X)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (lo hi : X → ℝ) (hl : Integrable lo μ) (hu : Integrable hi μ)
    {layer drift : ℝ}
    (lower : ∀ᵐ x ∂μ, lo x ≤ A.indicator (1 : X → ℝ) x)
    (upper : ∀ᵐ x ∂μ, A.indicator (1 : X → ℝ) x ≤ hi x)
    (hinitL : μ₀.real A - (∫ x, lo x ∂μ₀) ≤ layer)
    (hinitU : (∫ x, hi x ∂μ₀) - μ₀.real A ≤ layer)
    (hmoveL : |(∫ x, lo x ∂μ) - (∫ x, lo x ∂μ₀)| ≤ drift)
    (hmoveU : |(∫ x, hi x ∂μ) - (∫ x, hi x ∂μ₀)| ≤ drift) :
    |μ.real A - μ₀.real A| ≤ layer + drift := by
  have hi₁ : Integrable (A.indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator hA
  have h₁ := integral_mono_ae hl hi₁ lower
  have h₂ := integral_mono_ae hi₁ hu upper
  rw [integral_indicator_one hA] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁, hinitL, (abs_le.mp hmoveL).1],
    by linarith only [h₂, hinitU, (abs_le.mp hmoveU).2]⟩

/-- For actual energy and particle balances, lower bounds on the stored quantities
suffice to verify the operational transport clause. Each species and each prefix is
checked on its own volume, including arbitrarily small volumes around the axis. -/
theorem FinitePulseTransport.of_profile_floors {s : PulseSpec} {h : PulseHistory s.duration}
    (he : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
      (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
        (h.volume r).neoEnergy t)
    (hn : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
      let p := (h.volume r).species i
      p.inventory t = p.inventory 0 + (h.volume r).remainingParticles i t - p.neoParticles.total t)
    (heFloor : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
      (s.energyFloor r t : ℝ) ≤ (h.volume r).energy t)
    (hnFloor : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
      (s.inventoryFloor i r t : ℝ) ≤ ((h.volume r).species i).inventory t) :
    FinitePulseTransport s h := by
  refine ⟨he, hn, ?_, ?_⟩
  · intro r hr t ht
    linarith only [he r hr t ht, heFloor r hr t ht]
  · intro r hr t ht i
    have hb := hn r hr t ht i
    dsimp only at hb ⊢
    linarith only [hb, hnFloor r hr t ht i]

/-- Profile, fueling, power and exhaust requirements on the specified flat top. Alpha deposition
may lag births and at any time is bounded by the initial reservoir plus D–T alpha birth energy. -/
structure PulseOperatingLimits (s : PulseSpec) (h : PulseHistory s.duration) : Prop where
  core : ∀ r ∈ Icc (0 : ℝ) s.coreRadius.val, ∀ t ∈ Icc 0 s.duration, ∀ i,
    (s.densityFloor i r t).val ≤ ((h.volume r).species i).density t ∧
    (s.temperatureFloor i r t).val ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ Icc 0 s.duration, ∀ i, ((h.volume 1).species i).temperature t ≤ s.edgeLimit i
  aux : ∀ t ∈ Icc 0 s.duration, (h.volume 1).aux.rate t ∈ Icc (0 : ℝ) (s.auxLimit t)
  fueling : ∀ t ∈ Icc 0 s.duration, ∀ i,
    ((h.volume 1).species i).fueling.rate t ∈ Icc (0 : ℝ) (s.fuelingLimit i t)
  wall : ∀ t ∈ Icc 0 s.duration, h.wallTemperature t ∈ Icc (0 : ℝ) s.wallTempLimit ∧
    h.wallHeatFlux t ∈ Icc (0 : ℝ) s.wallFluxLimit
  /-- Unsigned deposition inside a surface cannot exceed the corresponding device input. -/
  localInputs : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (h.volume r).aux.rate t ∈ Icc (0 : ℝ) ((h.volume 1).aux.rate t) ∧
    (h.volume r).alphaDep.rate t ∈ Icc (0 : ℝ) ((h.volume 1).alphaDep.rate t) ∧
    0 ≤ (h.volume r).radiation.rate t ∧
    (h.volume r).fusion.rate t ∈ Icc (0 : ℝ) (h.fusion.rate t) ∧
    ∀ i, ((h.volume r).species i).fueling.rate t ∈
      Icc (0 : ℝ) (((h.volume 1).species i).fueling.rate t)
  alphaAvailable : ∀ t ∈ Icc 0 s.duration, (h.volume 1).alphaDep.total t ≤
    s.initialFastEnergy + (Fusion.alphaEnergy / Fusion.fusionEnergy) * h.fusion.total t

/-- Finite C2/C5 performance under the supplied physics, for the predeclared output convention. -/
@[expose] def FinitePulsePerformance (s : PulseSpec) (h : PulseHistory s.duration) : Prop :=
  s.goal.Met (FinitePulseTransport s h ∧ PulseOperatingLimits s h) (h.fusion.total s.duration)
    h.startupAbsorbed ((h.volume 1).aux.total s.duration)
    (h.grossCycleElectric - (h.drawnCycleElectric : ℝ))

/-- In a family with binary reactions, fuel dilution makes fusion power quadratic
in density while the thermal startup is linear. The required density-duration
product for absorbed gain is independent of a common factor in the device volume. -/
theorem FinitePulsePerformance.density_time_of_absorbed_gain {s : PulseSpec}
    {h : PulseHistory s.duration} {Q density volume w c : ℝ} (hq : 0 < Q)
    (goal : s.goal = .absorbedGain Q hq) (meets : FinitePulsePerformance s h)
    (hn : 0 < density) (hV : 0 < volume)
    (hs : w * density * volume ≤ h.startupAbsorbed)
    (hf : h.fusion.total s.duration ≤ c * density ^ 2 * volume * s.duration) :
    Q * w ≤ c * density * s.duration := by
  unfold FinitePulsePerformance at meets
  rw [goal] at meets
  obtain ⟨_, _, haux, _, hgain⟩ := meets
  apply le_of_mul_le_mul_right (a := density * volume) _ (mul_pos hn hV)
  linarith only [mul_le_mul_of_nonneg_left hs hq.le,
    mul_nonneg hq.le haux, hgain, hf]

/-- Every output target entails both the transport budgets and the core, source and wall limits. -/
theorem FinitePulsePerformance.maintained {s : PulseSpec} {h : PulseHistory s.duration}
    (c : FinitePulsePerformance s h) : FinitePulseTransport s h ∧ PulseOperatingLimits s h :=
  PulseGoal.Met.maintained c

/-- An interval of a successful operating pulse admits at most its duration
times the specified wall-flux ceiling in measured wall energy per area. -/
theorem FinitePulsePerformance.wall_energy_interval {s : PulseSpec} {h : PulseHistory s.duration}
    (met : FinitePulsePerformance s h) {a b : ℝ} (start : 0 ≤ a) (order : a ≤ b)
    (stop : b ≤ s.duration) (finite : IntervalIntegrable h.wallHeatFlux volume a b) :
    (∫ t in a..b, h.wallHeatFlux t) ≤ (b - a) * (s.wallFluxLimit : ℝ) := by
  have upper (t : ℝ) (ht : t ∈ Icc a b) : h.wallHeatFlux t ≤ s.wallFluxLimit :=
    (met.maintained.2.wall t ⟨start.trans ht.1, ht.2.trans stop⟩).2.2
  have cmp := intervalIntegral.integral_mono_on (μ := volume) order finite
    (intervalIntegrable_const (c := (s.wallFluxLimit : ℝ))) upper
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using cmp

/-- A measured cohort whose incident energy already exceeds the interval budget
excludes the pulse whenever that energy enters the declared wall readout. -/
theorem not_performance_of_wall_energy {s : PulseSpec} {h : PulseHistory s.duration}
    {a b energy : ℝ} (start : 0 ≤ a) (order : a ≤ b) (stop : b ≤ s.duration)
    (finite : IntervalIntegrable h.wallHeatFlux volume a b)
    (observed : energy ≤ ∫ t in a..b, h.wallHeatFlux t)
    (excess : (b - a) * (s.wallFluxLimit : ℝ) < energy) : ¬ FinitePulsePerformance s h :=
  fun met => excess.not_ge (observed.trans (met.wall_energy_interval start order stop finite))

/-- A kinetic closure that forces equal core and edge temperatures at even one
time is incompatible with a strictly cooler specified edge for that species. -/
theorem not_performance_of_equal_temperature {s : PulseSpec} {h : PulseHistory s.duration}
    (i : PulseSpecies) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) s.coreRadius.val)
    (ht : t ∈ Icc 0 s.duration) (contrast : (s.edgeLimit i : ℝ) < (s.temperatureFloor i r t).val)
    (equal : ((h.volume r).species i).temperature t = ((h.volume 1).species i).temperature t) :
    ¬ FinitePulsePerformance s h := by
  intro meets
  have limits := meets.maintained.2
  have upper := ((limits.core r hr t ht i).2.trans_eq equal).trans (limits.edge t ht i)
  exact (not_lt_of_ge upper) contrast

/-- Signed, surface-integrated species fluxes at one time and radius. Heat is measured in W
and particle flux in particles per second. -/
structure PulseFluxes where
  neoHeat : ℝ
  turbulentHeat : ℝ
  neoParticles : ℝ
  otherParticles : ℝ

/-- Flux vector appearing in the species and energy ledgers. -/
@[expose] def PulseSpeciesHistory.fluxesAt {T : ℝ} (p : PulseSpeciesHistory T) (t : ℝ) :
    PulseFluxes :=
  ⟨p.neoHeat.rate t, p.turbulentHeat.rate t, p.neoParticles.rate t, p.otherParticles.rate t⟩

/-- A supplied transport model on a fixed equilibrium. For a history, radius, time and radial
electric field it specifies a field closure and admissible species fluxes. Sets allow measured
uncertainties, rigorous envelopes or a singleton kinetic prediction. A slow-time ambipolar
model can impose `PulseVolume.AmbipolarAt` with its own impurity flux and root-selection law. -/
structure PulseKinetics (T : ℝ) where
  fieldLaw : PulseHistory T → ℝ → ℝ → ℝ → Prop
  fluxes : PulseHistory T → ℝ → ℝ → ℝ → PulseSpecies → Set PulseFluxes

/-- Every thermal species uses the same radial electric field over the entire transport domain. -/
@[expose] def PulseKinetics.Matches {T : ℝ} (k : PulseKinetics T) (h : PulseHistory T) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
    let e := h.radialElectricField r t
    k.fieldLaw h r t e ∧ ∀ i, ((h.volume r).species i).fluxesAt t ∈ k.fluxes h r t e i

end PlasmaLean.Contract

namespace PlasmaLean.Bridge.DesignContracts

open PlasmaLean.Contract

/-- Select the finite-pulse transport clause in the ordinary robust design interface.
The specification depends only on the design and operating input. The supplied physical
relation must establish that this very history arises on the equilibrium witness (including
geometry, finite pressure, consistent field closure, reaction rates and wall deposition).
Equilibrium, stability and component predicates are inherited from the design contract. -/
@[expose] def withFinitePulse {D Θ E : Type*} (c : DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec)
    (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop) : DesignContracts D Θ E :=
  { c with transport := fun d θ e => ∃ h, realizes d θ e h ∧ (kinetics d θ e).Matches h ∧
      FinitePulsePerformance (spec d θ) h }

/-- Unpacking a robust finite-pulse design exhibits one equilibrium for the transport solution,
stability and components at each admissible operating input. -/
theorem robust_withFinitePulse_iff {D Θ E : Type*} (c : DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) :
    RobustDesign (c.withFinitePulse spec kinetics realizes) d U ↔
    ∀ θ ∈ U, ∃ e, ∃ h, c.equilibrium d θ e ∧ c.stability d θ e ∧ realizes d θ e h ∧
      (kinetics d θ e).Matches h ∧ FinitePulsePerformance (spec d θ) h ∧ c.components d θ e := by
  constructor
  · intro h θ hθ
    obtain ⟨e, he, hs, ⟨tr, hr, hk, hp⟩, hc⟩ := h θ hθ
    exact ⟨e, tr, he, hs, hr, hk, hp, hc⟩
  · intro h θ hθ
    obtain ⟨e, tr, he, hs, hr, hk, hp, hc⟩ := h θ hθ
    exact ⟨e, he, hs, ⟨tr, hr, hk, hp⟩, hc⟩


/-- A rejected operating input excludes a robust design when every otherwise
admissible equilibrium and transport history at that input fails its pulse. -/
theorem not_robust_withFinitePulse_of_rejection {D Θ E : Type*} (c : DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop) {d : D} {U : Set Θ}
    {θ : Θ} (input : θ ∈ U) (rejected : ∀ e h, c.equilibrium d θ e → c.stability d θ e →
      c.components d θ e → realizes d θ e h → (kinetics d θ e).Matches h →
      ¬ FinitePulsePerformance (spec d θ) h) :
    ¬ RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨e, h, equilibrium, stable, actual, matched, pulse, components⟩ :=
    (robust_withFinitePulse_iff c spec kinetics realizes d U).mp robust θ input
  exact rejected e h equilibrium stable components actual matched pulse

end PlasmaLean.Bridge.DesignContracts
