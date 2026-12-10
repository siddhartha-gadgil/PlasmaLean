/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.VacuumPressure
public import PlasmaLean.Theory.Contract.FinitePulse
public import PlasmaLean.Kernel.Fusion
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

/-!
# Static pressure error at the prescribed dilute ignition

An isotropic Maxwell–Jüttner component contributes number density times
temperature in energy units to its pressure. The original mixture has two
positive-volume plateaus. A pressure balancing the fixed harmonic launch field
is constant. This gives pointwise and volume-normalized obstructions, including
an exclusion at the ordinary common-witness finite-pulse interface.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DiluteLaunchPressure

open Fields Set MeasureTheory Contract

/-- Measured number density in m⁻³ and pressure temperature in keV at ignition. -/
def hotReadings : PulseSpecies → ℝ × ℝ
  | .deuterium | .tritium => (5e19, 15)
  | .electron => (1e20, 15)

/-- The cold deuterons and electrons share 0.1 keV. Empty tritium reports zero. -/
def coldReadings : PulseSpecies → ℝ × ℝ
  | .deuterium | .electron => (1e13, 0.1)
  | .tritium => (0, 0)

/-- Pressure of the three isotropic species in pascals; initially no alpha is present. -/
def pressureOf (f : PulseSpecies → ℝ × ℝ) : ℝ :=
  let partialP (i : PulseSpecies) := (f i).1 * (f i).2
  Fusion.keV * (partialP .deuterium + partialP .tritium + partialP .electron)

/-- The exact SI pressures of the two prescribed preparations. -/
theorem nominal_pressures :
    pressureOf hotReadings = 480652.9902 ∧ pressureOf coldReadings = 0.0003204353268 := by
  norm_num [pressureOf, hotReadings, coldReadings, Fusion.keV]

/-- Unlike a moment-temperature profile, the pressure itself interpolates linearly
in the prescribed convex mixture because each species' bulk momentum vanishes. -/
def mixture (w : ℝ) : ℝ := w * pressureOf hotReadings + (1 - w) * pressureOf coldReadings

/-- Distinct profile and candidate calibration errors must together span the true contrast. -/
theorem two_reading_tolerance {H C z δh δc : ℝ} (hh : |z - H| ≤ δh) (hc : |z - C| ≤ δc) :
    H - C ≤ δh + δc := by
  linarith only [(abs_le.mp hh).1, (abs_le.mp hc).2]

/-- Every spatial constant misses at least one of the two exact nominal pressures by this much. -/
theorem sharp_uniform_floor (z : ℝ) :
    240326.4949397823366 ≤ max |z - pressureOf hotReadings| |z - pressureOf coldReadings| := by
  have h := two_reading_tolerance
    (le_max_left |z - pressureOf hotReadings| |z - pressureOf coldReadings|)
    (le_max_right |z - pressureOf hotReadings| |z - pressureOf coldReadings|)
  linarith only [h, nominal_pressures.1, nominal_pressures.2]

/-- The constant midpoint attains this lower bound uniformly on the entire mixture. -/
theorem midpoint_mixture_error {w : ℝ} (hw : w ∈ Icc 0 1) :
    |(pressureOf hotReadings + pressureOf coldReadings) / 2 - mixture w| ≤
      240326.4949397823366 := by
  rw [mixture, nominal_pressures.1, nominal_pressures.2]
  exact abs_le.mpr ⟨by linarith only [hw.2], by linarith only [hw.1]⟩

/-- The two actual interior point samples preclude static scalar balance on the harmonic
field even with separate pressure tolerances. -/
theorem no_approximate_balance {Ω : Set Space} {H : Space → Space} {q : Space → ℝ}
    {μ δh δc : ℝ} {xh xc : Space} (vac : Vacuum.VacuumField Ω H)
    (conn : IsPreconnected Ω) (hx : xh ∈ Ω) (hy : xc ∈ Ω)
    (hot : |q xh - pressureOf hotReadings| ≤ δh) (cold : |q xc - pressureOf coldReadings| ≤ δc)
    (tol : δh + δc < 480652.9898795646732) : ¬ VacuumPressure.BalanceOn μ H q Ω := by
  intro balance
  rw [← balance.pressure_eq_of_vacuum vac conn hx hy] at cold
  linarith only [two_reading_tolerance hot cold, tol, nominal_pressures.1, nominal_pressures.2]

/-- Exact launch failure is a property of the initial functions at any physical scale. -/
theorem no_exact_launch_balance {Ω : Set Space} {H : Space → Space} {w : Space → ℝ}
    {μ : ℝ} {xh xc : Space} (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω)
    (hx : xh ∈ Ω) (hy : xc ∈ Ω) (hot : w xh = 1) (cold : w xc = 0) :
    ¬ VacuumPressure.BalanceOn μ H (fun x => mixture (w x)) Ω := by
  apply no_approximate_balance (δh := 0) (δc := 0) vac conn hx hy
  · simp [hot, mixture]
  · simp [cold, mixture]
  · norm_num

/-- For two disjoint plateaus, their exact squared fitting costs add as a lower
bound for the true integral, whatever the profile in the rest of the domain. -/
theorem plateau_integral_lower {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (sep : Disjoint A B) {p : X → ℝ} {H C z : ℝ} (hot : EqOn p (fun _ => H) A)
    (cold : EqOn p (fun _ => C) B) (hi : Integrable (fun x => (p x - z) ^ 2) ν) :
    ν.real A * (H - z) ^ 2 + ν.real B * (C - z) ^ 2 ≤ ∫ x, (p x - z) ^ 2 ∂ν := by
  classical
  let f := A.indicator (fun _ => (H - z) ^ 2)
  let g := B.indicator (fun _ => (C - z) ^ 2)
  have hf : Integrable f ν := (integrable_const _).indicator ha
  have hg : Integrable g ν := (integrable_const _).indicator hb
  have hpoint (x : X) : f x + g x ≤ (p x - z) ^ 2 := by
    by_cases hxa : x ∈ A
    · have hxb : x ∉ B := fun hx => Set.disjoint_left.mp sep hxa hx
      simp [f, g, hxa, hxb, hot hxa]
    · by_cases hxb : x ∈ B
      · simp [f, g, hxa, hxb, cold hxb]
      · simp [f, g, hxa, hxb, sq_nonneg]
  have h := integral_mono (hf.add hg) hi hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hf hg] at h
  simpa only [f, g, integral_indicator_const _ ha, integral_indicator_const _ hb,
    smul_eq_mul] using h

/-- Weighted least squares minimized over the unknown constant pressure. -/
theorem weighted_fit_lower {a b H C z : ℝ} (hsum : 0 < a + b) :
    a * b * (H - C) ^ 2 / (a + b) ≤ a * (H - z) ^ 2 + b * (C - z) ^ 2 := by
  apply (div_le_iff₀ hsum).mpr
  nlinarith only [sq_nonneg (a * (H - z) + b * (C - z))]

/-- Combine the measured plateau fractions, a disjoint-volume integral and the
exact two-point least-squares formula. Use normalized Euclidean volume for RMS. -/
theorem pressure_mean_square_lower {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (sep : Disjoint A B) {p : X → ℝ} {H C z a b : ℝ} (hot : EqOn p (fun _ => H) A)
    (cold : EqOn p (fun _ => C) B) (hi : Integrable (fun x => (p x - z) ^ 2) ν)
    (fa : a ≤ ν.real A) (fb : b ≤ ν.real B) (hsum : 0 < a + b) :
    a * b * (H - C) ^ 2 / (a + b) ≤ ∫ x, (p x - z) ^ 2 ∂ν := by
  refine (weighted_fit_lower (z := z) hsum).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right fa (sq_nonneg _))
    (mul_le_mul_of_nonneg_right fb (sq_nonneg _))).trans
      (plateau_integral_lower ν ha hb sep hot cold hi)

/-- Normalized least-squares floor from a hot disk of radius r, a cold shell
starting at t, and the two original radius enclosures. -/
def geometryVariance (r t : ℝ) : ℝ :=
  let a := r ^ 2 / 1.00034 ^ 2
  let b := (0.99966 ^ 2 - t ^ 2) / 1.00034 ^ 2
  a * b * (pressureOf hotReadings - pressureOf coldReadings) ^ 2 / (a + b)

/-- The interval-protected geometry already forces over 211.7 kPa of RMS
error. The larger initial plateaus give over 230.9 kPa at ignition. -/
theorem nominal_rms_floors {s : ℝ} :
    (geometryVariance 0.65 0.80 ≤ s → 211731 < Real.sqrt s) ∧
    (geometryVariance 0.70 0.75 ≤ s → 230906 < Real.sqrt s) := by
  unfold geometryVariance
  rw [nominal_pressures.1, nominal_pressures.2]
  constructor <;> intro h <;> apply Real.lt_sqrt_of_sq_lt <;> norm_num at * <;> linarith

/-- Lower bound on the actual RMS error of any static pressure on the harmonic
field. The probability measure is the physical vessel volume divided by its
total volume. Only the two guaranteed interior plateau fractions are needed. -/
theorem rms_floor_of_static_balance {Ω : Set Space} {H : Space → Space} {μ : ℝ}
    {p q : Space → ℝ} {x₀ : Space} (vac : Vacuum.VacuumField Ω H)
    (conn : IsPreconnected Ω) (hx : x₀ ∈ Ω) (balance : VacuumPressure.BalanceOn μ H q Ω)
    (ν : Measure Space) [IsProbabilityMeasure ν] (inside : ∀ᵐ x ∂ν, x ∈ Ω) {A B : Set Space}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (sep : Disjoint A B)
    (hot : EqOn p (fun _ => pressureOf hotReadings) A)
    (cold : EqOn p (fun _ => pressureOf coldReadings) B)
    (hi : Integrable (fun x => (p x - q x) ^ 2) ν)
    (fa : 0.65 ^ 2 / 1.00034 ^ 2 ≤ ν.real A)
    (fb : (0.99966 ^ 2 - 0.80 ^ 2) / 1.00034 ^ 2 ≤ ν.real B) :
    211731 < Real.sqrt (∫ x, (p x - q x) ^ 2 ∂ν) := by
  have heq : (fun x => (p x - q x) ^ 2) =ᵐ[ν] (fun x => (p x - q x₀) ^ 2) := by
    filter_upwards [inside] with y hy
    rw [balance.pressure_eq_of_vacuum vac conn hy hx]
  rw [integral_congr_ae heq]
  exact nominal_rms_floors.1
    (pressure_mean_square_lower ν ha hb sep hot cold (hi.congr heq) fa fb (by norm_num))

/-- The actual history's separate species density and pressure temperature at ignition. -/
def launchReadings {T : ℝ} (history : PulseHistory T) (r : ℝ) (i : PulseSpecies) : ℝ × ℝ :=
  (((history.volume r).species i).density 0, ((history.volume r).species i).temperature 0)

/-- Robust finite-pulse acceptance is impossible if an allowed input has the indicated
fixed launch on the same decoded equilibrium. No later-time regularity is used. -/
theorem no_fixed_launch_robust {D Θ E : Type*} (c : Bridge.DesignContracts D Θ E)
    (spec : D → Θ → PulseSpec) (kinetics : ∀ d θ, E → PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, E → PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U) (pressure : E → Space → ℝ)
    {Ω : Set Space} {H : Space → Space} {μ rh rc δh δc : ℝ} {xh xc : Space}
    (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω) (hx : xh ∈ Ω) (hy : xc ∈ Ω)
    (physical : ∀ e, c.equilibrium d θ e → VacuumPressure.BalanceOn μ H (pressure e) Ω)
    (launch : ∀ e history, realizes d θ e history →
      launchReadings history rh = hotReadings ∧ launchReadings history rc = coldReadings ∧
      |pressure e xh - pressureOf (launchReadings history rh)| ≤ δh ∧
      |pressure e xc - pressureOf (launchReadings history rc)| ≤ δc)
    (tol : δh + δc < 480652.9898795646732) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro cert
  obtain ⟨e, h, he, _, hr, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      cert θ admissible
  obtain ⟨hhot, hcold, h₁, h₂⟩ := launch e h hr
  rw [hhot] at h₁
  rw [hcold] at h₂
  exact no_approximate_balance vac conn hx hy h₁ h₂ tol (physical e he)

end PlasmaLean.Design.DiluteLaunchPressure
