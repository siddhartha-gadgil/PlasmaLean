/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConcentricPressureBand
public import PlasmaLean.Design.ProtectedPulsePerformance
public import PlasmaLean.Theory.Equilibrium.WallVirial
import Mathlib.Tactic

/-! # Interior horizontal momentum on the protected finite pulse

The observation surface lies in a homogeneous cold collar. It can have
nonzero normal magnetic field. Work and momentum moments are divided by the
volume inside this observation surface, and use laboratory Cartesian axes.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ShieldedPulseEquilibrium
open MeasureTheory Set Equilibrium.WallVirial

/-- The exact tube volumes include the toroidal volume Jacobian. -/
theorem hot_mean {mean : ℝ} (measured : 430885 * (0.65 / 0.81) ^ 2 ≤ mean) :
    277471.28 < mean := by linarith only [measured]

/-- A local scalar equilibrium pays the horizontal stress bill on the actual
observation surface, even when a trial interior magnetic field has free flux. -/
theorem collar_work {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {μ pc : ℝ} (permeability : 1.25e-6 ≤ μ) (cold : pc ≤ 0.001)
    {A : Set X} (meas : MeasurableSet A) (size : (0.65 / 0.81) ^ 2 ≤ ν.real A)
    {B H : X → Vec3} {p : X → ℝ} {W V : Fin 3 → Fin 3 → ℝ}
    (trial : AffineBalance ν μ p B W) (ref : AffineBalance ν μ (fun _ => pc) H V)
    (hot : ∀ x ∈ A, 430885 ≤ p x) (rest : ∀ x ∉ A, 0 ≤ p x)
    (vertical : (∫ x, H x 2 ^ 2 ∂ν) ≤ 0.1 ^ 2) :
    546940 < (W 0 0 + W 1 1) - (V 0 0 + V 1 1) := by
  have hm : 0 < μ := by linarith only [permeability]
  have mass := hot_mean (ProtectedPulsePerformance.reserve_of_overlap ν A meas p
    trial.pressure (by norm_num) hot rest size)
  have bal := horizontal_comparison trial ref
  rw [integral_sub trial.pressure ref.pressure, integral_const] at bal
  simp only [probReal_univ, one_smul] at bal
  by_contra! low
  have hdiff : 8002.55 < 2 * ((∫ x, p x ∂ν) - pc) - ((W 0 0 + W 1 1) - (V 0 0 + V 1 1)) := by
    linarith only [mass, cold, low]
  have price := mul_lt_mul_of_pos_left hdiff hm
  have lower := mul_le_mul_of_nonneg_right permeability (by norm_num : 0 ≤ (8002.55 : ℝ))
  have pos := integral_nonneg (μ := ν) (fun x => sq_nonneg (B x 2))
  linarith only [bal, vertical, price, lower, pos]

/-- With a matched cold trace the actual physical momentum source is
strictly positive. The hot moment is the sum of the two horizontal particle
stresses, so no assumption about transition isotropy enters. -/
theorem kinetic_force {μ pc particle electric magnetic reference momentumRate work : ℝ}
    (permeability : 1.25e-6 ≤ μ) (cold : pc ≤ 0.001)
    (hot : 2 * 430885 * (0.65 / 0.81) ^ 2 ≤ particle)
    (fields : 0 ≤ electric ∧ 0 ≤ magnetic) (guide : reference ≤ 0.1 ^ 2)
    (balance : μ * (momentumRate + work) =
      μ * (particle - 2 * pc + electric) + magnetic - reference) :
    546940 < momentumRate + work := by
  have hm : 0 < μ := by linarith only [permeability]
  by_contra! low
  have diff : 8002.55 < particle - 2 * pc + electric - (momentumRate + work) := by
    linarith only [hot, cold, fields.1, low]
  have lower := mul_le_mul_of_nonneg_right permeability (by norm_num : 0 ≤ (8002.55 : ℝ))
  linarith only [balance, fields.2, guide, lower, mul_lt_mul_of_pos_left diff hm]

/-- Faraday's law tested against the curl-free reference supplies a boundary
electric reading even on a cut that is crossed by magnetic lines. -/
theorem faraday_pairing (pair boundary : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (initial : pair 0 = 0) (cont : ContinuousOn pair (Icc 0 t))
    (der : ∀ s ∈ Ioo 0 t, HasDerivAt pair (-boundary s) s)
    (shield : ∀ s ∈ Ioo 0 t, boundary s = 0) : pair t = 0 := by
  rcases eq_or_lt_of_le ht with hz | hp
  · simpa only [← hz] using initial
  obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope pair (fun z => -boundary z) hp cont der
  rw [shield s hs, neg_zero, initial, sub_zero, sub_zero] at slope
  exact (div_eq_zero_iff.mp slope.symm).resolve_right hp.ne'

/-- The full scalar virial needs no small vertical guide when the Faraday
pairing is measured. Balanced internal sheets obey the same affine tests. -/
theorem full_collar_work {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {μ pc : ℝ} (hm : 0 < μ) (cold : pc ≤ 0.001)
    {A : Set X} (meas : MeasurableSet A) (size : (0.65 / 0.81) ^ 2 ≤ ν.real A)
    {B H : X → Vec3} {p : X → ℝ} {W V : Fin 3 → Fin 3 → ℝ}
    (trial : AffineBalance ν μ p B W) (ref : AffineBalance ν μ (fun _ => pc) H V)
    (hot : ∀ x ∈ A, 430885 ≤ p x) (rest : ∀ x ∉ A, 0 ≤ p x)
    (pair : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = 0) :
    832413.8 < (W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2) := by
  have mass := hot_mean (ProtectedPulsePerformance.reserve_of_overlap ν A meas p
    trial.pressure (by norm_num) hot rest size)
  have bal := full_orthogonal_comparison trial ref pair
  rw [integral_sub trial.pressure ref.pressure, integral_const] at bal
  simp only [probReal_univ, one_smul] at bal
  have pos : 0 ≤ ∫ x, squareStrength (B x - H x) ∂ν :=
    integral_nonneg (fun x => by unfold squareStrength; positivity)
  by_contra! low
  have deficit : 0 < 3 * ((∫ x, p x ∂ν) - pc) -
      ((W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2)) := by linarith only [mass, cold, low]
  linarith only [bal, pos, mul_pos deficit hm]

/-- Full kinetic momentum also pays for a magnetic field change and for any
electric field in the observation volume. An imposed electric boundary
signal can change the measured magnetic pairing. Units are Pa and T². -/
theorem full_kinetic_force {μ pc particle electric dist pair rate work : ℝ}
    (hm : 0 < μ) (cold : pc ≤ 0.001)
    (hot : 3 * 430885 * (0.65 / 0.81) ^ 2 ≤ particle)
    (extra : 0 ≤ electric ∧ 0 ≤ dist)
    (balance : μ * (rate + work) = μ * (particle - 3 * pc + electric) + dist / 2 + pair) :
    μ * 832413.8 + pair < μ * (rate + work) := by
  have gap : 832413.8 < particle - 3 * pc := by linarith only [hot, cold]
  linarith only [mul_lt_mul_of_pos_left gap hm, mul_nonneg hm.le extra.1, extra.2, balance]

/-- Positivity of the actual horizontal particle momentum flux also holds
for nonthermal, anisotropic populations with positive relativistic energy. -/
theorem particle_horizontal_nonneg {X : Type*} [MeasurableSpace X] (m : Measure X)
    (px py w : X → ℝ) (massWeight : 0 ≤ᵐ[m] w) :
    0 ≤ ∫ x, w x * ((px x)^2 + (py x)^2) ∂m := by
  apply integral_nonneg_of_ae
  filter_upwards [massWeight] with x hx
  exact mul_nonneg hx (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Integrate physical momentum change on any delayed subinterval. -/
theorem momentum_growth (moment rate : ℝ → ℝ) {a b floor : ℝ} (hab : a < b)
    (cont : ContinuousOn moment (Icc a b))
    (der : ∀ t ∈ Ioo a b, HasDerivAt moment (rate t) t)
    (scalar : ∀ t ∈ Ioo a b, floor < rate t) :
    floor * (b-a) < moment b - moment a := by
  obtain ⟨t, ht, value⟩ := exists_hasDerivAt_eq_slope moment rate hab cont der
  exact (lt_div_iff₀ (sub_pos.mpr hab)).mp ((scalar t ht).trans_eq value)

/-- Pressure error needed for a horizontal affine fit at the original
traction. Here the observed integral of absolute error is per enclosed m³. -/
theorem pressure_fit_error {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (p fitted : X → ℝ) (ip : Integrable p ν) (iq : Integrable fitted ν)
    (hot : 277471.28 < ∫ x, p x ∂ν) (fit : (∫ x, fitted x ∂ν) ≤ 4000.001) :
    273471.27 < ∫ x, |p x - fitted x| ∂ν := by
  have bound := @abs_integral_le_integral_abs _ _ ν (fun x => p x - fitted x)
  have pos := le_abs_self (∫ x, p x - fitted x ∂ν)
  rw [integral_sub ip iq] at bound pos
  linarith only [hot, fit, bound, pos]

/-- The same finite-pulse witness must provide both the equilibrium
stress and the physical hot readings, even when the observing time and
observation volume are chosen independently of the field parameters. -/
theorem no_cold_collar_design {D Θ W X : Type*} [MeasurableSpace X]
    (c : Bridge.DesignContracts D Θ W) (spec : D → Θ → Contract.PulseSpec)
    (kinetics : ∀ d θ, W → Contract.PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, W → Contract.PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (ν : Measure X) [IsProbabilityMeasure ν] {μ pc : ℝ}
    (permeability : 1.25e-6 ≤ μ) (cold : pc ≤ 0.001)
    (A : Set X) (meas : MeasurableSet A) (size : (0.65 / 0.81) ^ 2 ≤ ν.real A)
    (p : W → X → ℝ) (B : W → X → Vec3) (H : X → Vec3)
    (load : W → Fin 3 → Fin 3 → ℝ) (refLoad : Fin 3 → Fin 3 → ℝ)
    (ref : AffineBalance ν μ (fun _ => pc) H refLoad)
    (vertical : (∫ x, H x 2 ^ 2 ∂ν) ≤ 0.1 ^ 2)
    (eqn : ∀ w, c.equilibrium d θ w → AffineBalance ν μ (p w) (B w) (load w))
    (readout : ∀ w h, realizes d θ w h → Contract.FinitePulsePerformance (spec d θ) h →
      (∀ x ∈ A, 430885 ≤ p w x) ∧ (∀ x ∉ A, 0 ≤ p w x) ∧
      (load w 0 0 + load w 1 1) - (refLoad 0 0 + refLoad 1 1) ≤ 546940) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨w, h, hw, _, real, _, met, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      robust θ admissible
  obtain ⟨hot, rest, limit⟩ := readout w h real met
  exact (not_lt_of_ge limit)
    (collar_work permeability cold meas size (eqn w hw) ref hot rest vertical)

end PlasmaLean.Design.ShieldedPulseEquilibrium
