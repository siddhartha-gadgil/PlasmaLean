/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BurnEquilibriumDistance
public import PlasmaLean.Design.FermionWallPressure
public import PlasmaLean.Theory.Equilibrium.HarmonicRescaling
import all PlasmaLean.Design.FermionWallPressure

/-!
# The material wall and a finite-pressure pulse on the frozen Hodge field

The incidence and kinetic stress belong to the same wall-frame particle trace.
The wall laws below are the moment consequences of semiclassical occupation,
specular reflection, and local neutrality for D, T, electrons and stripped helium.
The readout measure describes a spatially resolved monitor or a normalized
average over its actual aperture.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HarmonicPulseWallExclusion

open Contract Fields FermionWallPressure Filter MeasureTheory Set
open BurnEquilibriumDistance ProtectedPulsePerformance
open scoped NNReal Topology

/-- The electron packing bound at trial momentum divided by mass 165 km/s. -/
def densitySlope : ℝ := 3 * 1.000001 / (9.109e-31 * 165000 ^ 2)

/-- The density intercept comes from the finite momentum volume of a filled ball. -/
def densityIntercept : ℝ := (8 * (22 / 7) / 15) * spinCap * (9.11e-31 * 165000) ^ 3

/-- With the relativistic inertia measure, `w = |v_n|` and `k = K/(γm)`.
The sum of incoming and returned kinetic energy controls the cubic velocity
moment. This form allows arbitrary angular scattering and active material. -/
theorem crossing_support {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    (w k : Y → ℝ) {P I R u : ℝ} (hu : 0 ≤ u) (hw : ∀ᵐ y ∂ρ, 0 ≤ w y)
    (shell : ∀ᵐ y ∂ρ, w y ^ 2 ≤ 2 * k y) (iw₂ : Integrable (fun y => w y ^ 2) ρ)
    (iw₃ : Integrable (fun y => w y ^ 3) ρ) (ikw : Integrable (fun y => k y * w y) ρ)
    (pressure : (∫ y, w y ^ 2 ∂ρ) = P) (halves : (∫ y, k y * w y ∂ρ) = I + R) :
    3 * u * P - u ^ 3 * ρ.real univ ≤ 8 * ((I + R) / 2) := by
  apply speed_moment_support ρ w hu hw iw₂ iw₃ pressure
  have h := integral_mono_ae iw₃ (ikw.const_mul 2) (by
    filter_upwards [hw, shell] with y hy hs
    change w y ^ 3 ≤ 2 * (k y * w y)
    linarith only [mul_le_mul_of_nonneg_right hs hy])
  rw [integral_const_mul, halves] at h
  linarith only [h]

/-- Returning at most the incident kinetic power suffices for the same
one-way support inequality as specular reflection. -/
theorem passive_support {P M I R u : ℝ} (scatter : 3 * u * P - u ^ 3 * M ≤ 8 * ((I + R) / 2))
    (passive : R ≤ I) : 3 * u * P - u ^ 3 * M ≤ 8 * I := by
  linarith only [scatter, passive]

/-- SI moments of an eligible gas-side wall trace. The pressure and kinetic
power are measured in the wall frame, excluding field traction and rest energy. -/
structure WallMoments where
  /-- Total particle normal stress in Pa. -/
  normal : ℝ
  /-- One third of the kinetic stress trace in Pa. -/
  scalar : ℝ
  /-- Local electron number density in inverse cubic metres. -/
  electrons : ℝ
  /-- Relativistic inertial mass density in kg/m³. -/
  inertia : ℝ
  /-- Gross one-way kinetic power into the material in W/m². -/
  gross : ℝ
  /-- The electron phase-space packing estimate, including the spin-two intercept. -/
  packed : electrons ≤ densitySlope * scalar + densityIntercept
  /-- Neutral mixture composition and the pressure bound on nonrest mass. -/
  neutral : inertia ≤ 5.011e-27 * electrons + 3 * scalar / 299792458 ^ 2
  /-- The cubic velocity-moment inequality for an energy-passive particle trace. -/
  speed : ∀ u : ℝ, 0 ≤ u → 3 * u * normal - u ^ 3 * inertia ≤ 8 * gross

/-- Scaling every distribution down preserves the electron occupation ceiling.
Neutrality and the velocity-moment bound scale exactly. -/
def WallMoments.attenuate (w : WallMoments) (k : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1) : WallMoments where
  normal := k * w.normal
  scalar := k * w.scalar
  electrons := k * w.electrons
  inertia := k * w.inertia
  gross := k * w.gross
  packed := by
    have h := mul_le_mul_of_nonneg_left w.packed hk
    have positive : 0 ≤ densityIntercept := by norm_num [densityIntercept, spinCap]
    linarith only [h, mul_nonneg (sub_nonneg.mpr hk1) positive]
  neutral := by linarith only [mul_le_mul_of_nonneg_left w.neutral hk]
  speed u hu := by linarith only [mul_le_mul_of_nonneg_left (w.speed u hu) hk]

/-- Both scale-free wall bounds. At or above the operating floor, a bounded
ratio of scalar to normal stress suffices. Scalar equal to normal improves the
coefficient to over 104 MW/m². No absolute upper pressure is prescribed. -/
theorem relative_incidence (w : WallMoments) (floor : 429000 ≤ w.normal) :
    (429000 * w.scalar ≤ 481000 * w.normal →
      100453053 * w.normal < 429000 * w.gross) ∧
    (w.scalar ≤ w.normal → 104000000 * w.normal < 429000 * w.gross) := by
  have pos : 0 < w.normal := by linarith only [floor]
  let k := 429000 / w.normal
  have hk : 0 ≤ k := div_nonneg (by norm_num) pos.le
  have hk1 : k ≤ 1 := (div_le_one pos).mpr floor
  let v := w.attenuate k hk hk1
  have exactP : v.normal = 429000 := div_mul_cancel₀ _ pos.ne'
  have undo {L : ℝ} (small : L < v.gross) : L * w.normal < 429000 * w.gross := by
    change L < 429000 / w.normal * w.gross at small
    rw [div_mul_eq_mul_div] at small
    exact (lt_div_iff₀ pos).mp small
  have packed : v.electrons ≤ 3 * 1.000001 * v.scalar / (9.109e-31 * 165000 ^ 2) +
      (8 * (22 / 7) / 15) * spinCap * (9.11e-31 * 165000) ^ 3 := by
    simpa only [densitySlope, densityIntercept, div_mul_eq_mul_div] using v.packed
  constructor
  · intro ratio
    have sc : v.scalar ≤ 481000 := by
      change 429000 / w.normal * w.scalar ≤ 481000
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ pos).mpr ratio
    have ne := electron_density_ceiling sc packed
    have mass := mixture_inertia ne.le (v.neutral.trans (by linarith only [sc]))
    apply undo
    linarith only [exactP, mass, v.speed 940 (by norm_num)]
  · intro iso
    have sc : v.scalar ≤ 429000 := (mul_le_mul_of_nonneg_left iso hk).trans_eq exactP
    have ne : v.electrons < 9.104e25 := by
      norm_num [spinCap] at packed
      linarith only [packed, sc]
    have mass : v.inertia < 0.45621 := by linarith only [v.neutral, ne, sc]
    apply undo
    linarith only [exactP, mass, v.speed 970 (by norm_num)]

/-- The gas pressure trace of a constant interior pressure is that same constant,
even if the function's value assigned outside the open plasma is unrelated. -/
theorem pressure_at_wall {Ω : Set Space} {x y : Space} {p : Space → ℝ} {P : ℝ}
    (hy : y ∈ closure Ω) (trace : Tendsto p (𝓝[Ω] y) (𝓝 P))
    (uniform : ∀ z ∈ Ω, p z = p x) : P = p x := by
  have : (𝓝[Ω] y).NeBot := mem_closure_iff_clusterPt.mp hy
  exact tendsto_nhds_unique_of_eventuallyEq trace tendsto_const_nhds
    (Filter.Eventually.mono (show ∀ᶠ z in 𝓝[Ω] y, z ∈ Ω from self_mem_nhdsWithin) uniform)

/-- Measurements connecting one thermal profile and one material aperture to
the same instantaneous scalar equilibrium pressure and kinetic pulse history.
The monitor may upper-bound the indicated mean, as for a peak-flux specification. -/
structure OperatingReadout {X : Type*} [MeasurableSpace X] (Ω : Set Space) (p : Space → ℝ)
    (h : PulseHistory 1.5) (r t : ℝ) (ν : Measure X) where
  /-- A core point sampled by the thermal profile. -/
  core : Space
  /-- The core sample is in the connected plasma. -/
  inside : core ∈ Ω
  /-- D, T and electron profile pressure is a lower bound on total pressure. -/
  corePressure : profilePressure h r t ≤ p core
  /-- The local kinetic trace, using the actual normal at almost every sampled point. -/
  wall : X → WallMoments
  /-- Spatial position of each sample in the material aperture. -/
  position : X → Space
  /-- The measuring aperture samples the material boundary. -/
  boundary : ∀ᵐ y ∂ν, position y ∈ frontier Ω
  /-- The scalar equilibrium pressure supplies the gas-side kinetic normal stress. -/
  gasTrace : ∀ᵐ y ∂ν, Tendsto p (𝓝[Ω] (position y)) (𝓝 (wall y).normal)
  /-- The stress trace-to-normal ratio is bounded throughout the readout. -/
  ratio : ∀ᵐ y ∂ν, 429000 * (wall y).scalar ≤ 481000 * (wall y).normal
  /-- Actual gross incidence is integrable on this aperture. -/
  integrable : Integrable (fun y => (wall y).gross) ν
  /-- The history records or bounds the same gross incidence. -/
  monitor : (∫ y, (wall y).gross ∂ν) ≤ h.wallHeatFlux t

variable {Ω C : Set Space} {μ : ℝ} {p f : Space → ℝ} {H B : Space → Space}
  {V : ℝ≥0} {h : PulseHistory 1.5} {r t : ℝ}
  {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- A maintained core forces a constant-pressure equilibrium's wall monitor
above 100 MW/m². This proof integrates the local kinetic bound on its aperture. -/
theorem constant_pressure_monitor (d : OperatingReadout Ω p h r t ν)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (met : FinitePulsePerformance (operatingPoint V) h)
    (uniform : ∀ z ∈ Ω, p z = p d.core) : 100453053 ≤ h.wallHeatFlux t := by
  have hot := (core_profile_pressure met hr ht).trans d.corePressure
  have localBound : ∀ᵐ y ∂ν, 100453053 ≤ (d.wall y).gross := by
    filter_upwards [d.boundary, d.gasTrace, d.ratio] with y hy trace ratio
    have floor := hot.trans_eq (pressure_at_wall (frontier_subset_closure hy) trace uniform).symm
    have power := (relative_incidence (d.wall y) floor).1 ratio
    linarith only [floor, power]
  have averaged := integral_mono_ae (integrable_const (100453053 : ℝ)) d.integrable localBound
  exact (by simpa using averaged : 100453053 ≤ ∫ y, (d.wall y).gross ∂ν).trans d.monitor

private theorem excluded (d : OperatingReadout Ω p h r t ν)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (uniform : VacuumPressure.BalanceOn μ B p Ω → ∀ z ∈ Ω, p z = p d.core) :
    ¬ (VacuumPressure.BalanceOn μ B p Ω ∧ FinitePulsePerformance (operatingPoint V) h) := by
  rintro ⟨bal, met⟩
  have hot := constant_pressure_monitor d hr ht met (uniform bal)
  have cap := ((met.maintained.2.wall t ht).2).2
  change h.wallHeatFlux t ≤ 600 at cap
  linarith only [hot, cap]

/-- On the original frozen vacuum guide, matching the core and actual material
readout excludes every static scalar-pressure witness for the maintained history. -/
theorem no_frozen_harmonic_pulse (d : OperatingReadout Ω p h r t ν)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω) :
    ¬ (VacuumPressure.BalanceOn μ H p Ω ∧ FinitePulsePerformance (operatingPoint V) h) :=
  excluded d hr ht fun bal _ hz => bal.pressure_eq_of_vacuum vac conn hz d.inside

/-- Analytic continuations whose magnetic current vanishes on a nonempty open
vacuum patch have the same incompatibility, even if their boundary period is free. -/
theorem no_analytic_collar_pulse (d : OperatingReadout Ω p h r t ν)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (ho : IsOpen Ω) (conn : IsPreconnected Ω) (analytic : AnalyticOnNhd ℝ B Ω)
    (vac : Vacuum.VacuumField C B) {z : Space} (hz : z ∈ Ω) (hc : z ∈ C) :
    ¬ (VacuumPressure.BalanceOn μ B p Ω ∧ FinitePulsePerformance (operatingPoint V) h) :=
  excluded d hr ht fun bal _ hy => bal.pressure_eq_of_analytic_vacuum_collar
    ho conn analytic vac hz hc hy d.inside

/-- The same wall/operating incompatibility for divergence-free smooth
multipliers of an analytic vacuum guide with measured along-field variation. -/
theorem no_direction_preserving_pulse (d : OperatingReadout Ω p h r t ν)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω) (analytic : AnalyticOnNhd ℝ H Ω)
    (smooth : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y)
    (div : ∀ y ∈ Ω, Vacuum.fieldDiv (fun x => f x • H x) y = 0)
    (variation : ∃ y ∈ Ω, fderiv ℝ (fun x => ‖H x‖ ^ 2) y (H y) ≠ 0) :
    ¬ (VacuumPressure.BalanceOn μ (fun x => f x • H x) p Ω ∧
      FinitePulsePerformance (operatingPoint V) h) :=
  excluded d hr ht fun bal _ hy =>
    (HarmonicRescaling.rescaled_equilibrium_constants_of_variation vac conn analytic smooth div
      bal variation hy d.inside).2

/-- One admissible input whose original equilibrium and history enforce the
frozen field and the material readout excludes the robust engineering design.
All other operating inputs, and its stability and component predicates, are free. -/
theorem no_frozen_robust_design {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (kinetics : D → Θ → E → PulseKinetics 1.5)
    (realizes : D → Θ → E → PulseHistory 1.5 → Prop)
    (design : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U) (pressure : E → Space → ℝ)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω)
    (original : ∀ e, c.equilibrium design θ e → VacuumPressure.BalanceOn μ H (pressure e) Ω)
    (material : ∀ e history, realizes design θ e history →
      Nonempty (OperatingReadout Ω (pressure e) history r t ν)) :
    ¬ Bridge.RobustDesign (c.withFinitePulse (fun _ _ => operatingPoint V) kinetics realizes)
      design U := by
  intro robust
  obtain ⟨e, history, he, _, realized, _, met, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c (fun _ _ => operatingPoint V)
      kinetics realizes design U).mp robust θ admissible
  obtain ⟨readout⟩ := material e history realized
  exact no_frozen_harmonic_pulse readout hr ht vac conn ⟨original e he, met⟩

end PlasmaLean.Design.HarmonicPulseWallExclusion
