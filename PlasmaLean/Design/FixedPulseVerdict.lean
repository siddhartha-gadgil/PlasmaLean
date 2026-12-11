/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DiluteLaunchPressure
public import PlasmaLean.Design.ShieldedPulseEquilibrium
import Mathlib.Tactic

/-! # A common-witness verdict for the fixed dilute shaped-wall pulse

A positive, normalized time exposure can represent a single snapshot, a shifted
gate, or a nonuniform diagnostic. The integrated trace uses the actual magnetic
second moment. The magnetic pairing may have a calibration error, and the
pressure and cut traction may be fitted. All costs below are in Pa except for
the explicitly displayed magnetic pairing in T².
-/

public section
noncomputable section

namespace PlasmaLean.Design.FixedPulseVerdict

open MeasureTheory Set Equilibrium.WallVirial
open scoped RealInnerProductSpace

/-- Signed full-dilation residual on the interior cut. Here `energy` is the
volume mean of |B−H|²/(2μ), `pair` the mean of (B−H)·H, and `work` the
relative cut-traction moment per volume with the same full dilation. -/
def traceResidual (μ pc p energy pair work : ℝ) : ℝ :=
  3 * (p - pc) + energy + pair / μ - work

private theorem strength_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → Vec3} (h : ∀ i, MemLp (fun x => F x i) 2 ν) :
    Integrable (fun x => squareStrength (F x)) ν :=
  ((h 0).integrable_sq.add (h 1).integrable_sq).add (h 2).integrable_sq

/-- Exact scalar equilibrium makes the trace residual vanish for arbitrary
field pairing. No matching of flux or boundary work is assumed. -/
theorem static_trace {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {μ pc : ℝ} (hm : 0 < μ) {p : X → ℝ} {B H : X → Vec3} {W V : Fin 3 → Fin 3 → ℝ}
    (trial : AffineBalance ν μ p B W) (ref : AffineBalance ν μ (fun _ => pc) H V) :
    traceResidual μ pc (∫ x, p x ∂ν) ((∫ x, squareStrength (B x - H x) ∂ν) / (2 * μ))
      (∫ x, (B x - H x) ⬝ᵥ H x ∂ν)
      ((W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2)) = 0 := by
  have hdiff := strength_integrable (F := fun x => B x - H x)
    (fun i => (trial.field i).sub (ref.field i))
  have dot (x : X) : (B x - H x) ⬝ᵥ H x =
      (squareStrength (B x) - squareStrength (H x) - squareStrength (B x - H x)) / 2 := by
    simp [dotProduct, Fin.sum_univ_three, squareStrength]
    ring
  have b := full_comparison trial ref
  rw [integral_sub trial.pressure ref.pressure, integral_const, probReal_univ, one_smul] at b
  simp_rw [dot]
  have hi : Integrable (fun x => squareStrength (B x) - squareStrength (H x)) ν :=
    (strength_integrable trial.field).sub (strength_integrable ref.field)
  rw [integral_div, integral_sub hi hdiff, integral_sub (strength_integrable trial.field)
    (strength_integrable ref.field)]
  unfold traceResidual
  field_simp [hm.ne']
  linarith only [b]

/-- Average the physical second moment before evaluating the affine test.
Positive probability exposures include observations concentrated at one time. -/
theorem exposure_residual {T : Type*} [MeasurableSpace T] (η : Measure T) [IsProbabilityMeasure η]
    {μ pc : ℝ} {p energy pair work : T → ℝ} (hp : Integrable p η)
    (he : Integrable energy η) (hc : Integrable pair η) (hw : Integrable work η) :
    (∫ t, traceResidual μ pc (p t) (energy t) (pair t) (work t) ∂η) =
      traceResidual μ pc (∫ t, p t ∂η) (∫ t, energy t ∂η)
        (∫ t, pair t ∂η) (∫ t, work t ∂η) := by
  have h₁ : Integrable (fun t => 3 * (p t - pc)) η := (hp.sub (integrable_const pc)).const_mul 3
  have h₂ : Integrable (fun t => 3 * (p t - pc) + energy t) η := h₁.add he
  have h₃ : Integrable (fun t => 3 * (p t - pc) + energy t + pair t / μ) η :=
    h₂.add (hc.div_const μ)
  unfold traceResidual
  rw [integral_sub h₃ hw, integral_add h₂ (hc.div_const μ), integral_add h₁ he,
    integral_const_mul, integral_sub hp (integrable_const pc), integral_div, integral_const,
    probReal_univ, one_smul]

/-- The hot/cold interior cut gives a residual with a fixed sign. A fit
must pay jointly for pressure, traction, magnetic pairing, and any tolerance
permitted on the signed average equilibrium residual itself. -/
theorem exposure_fit_budget {T : Type*} [MeasurableSpace T] (η : Measure T) [IsProbabilityMeasure η]
    {μ pc : ℝ} (hm : 0 < μ) (cold : pc ≤ 0.001) {observed p energy pair work : T → ℝ}
    (ho : Integrable observed η) (hp : Integrable p η) (he : Integrable energy η)
    (hc : Integrable pair η) (hw : Integrable work η)
    (hot : ∀ᵐ t ∂η, 430885 * (0.65 / 0.81) ^ 2 ≤ observed t) :
    832413.8 + (∫ t, energy t ∂η) <
      3 * (∫ t, |observed t - p t| ∂η) + |∫ t, work t ∂η| + |∫ t, pair t ∂η| / μ +
      |∫ t, traceResidual μ pc (p t) (energy t) (pair t) (work t) ∂η| := by
  have obs := integral_mono_ae (integrable_const _) ho hot
  simp only [integral_const, probReal_univ, one_smul] at obs
  have dp := @abs_integral_le_integral_abs _ _ η (fun t => observed t - p t)
  rw [integral_sub ho hp] at dp
  have gap := (le_abs_self _).trans dp
  rw [exposure_residual η hp he hc hw]
  have hr := le_abs_self (traceResidual μ pc (∫ t, p t ∂η) (∫ t, energy t ∂η)
    (∫ t, pair t ∂η) (∫ t, work t ∂η))
  unfold traceResidual at hr ⊢
  have hc' := div_le_div_of_nonneg_right (neg_le_abs (∫ t, pair t ∂η)) hm.le
  rw [neg_div] at hc'
  linarith only [obs, cold, gap, hr, hc', le_abs_self (∫ t, work t ∂η)]

/-- Imperfect Faraday shielding allows magnetic pairing to accumulate from
ignition until the actual observation time, including prior to a delayed gate. -/
theorem faraday_drift {C u : ℝ → ℝ} {t L : ℝ} (ht : 0 ≤ t) (initial : C 0 = 0)
    (cont : ContinuousOn C (Icc 0 t)) (der : ∀ s ∈ Ioo 0 t, HasDerivAt C (-u s) s)
    (bound : ∀ s ∈ Ioo 0 t, |u s| ≤ L) : |C t| ≤ L * t := by
  rcases eq_or_lt_of_le ht with eq | pos
  · simp [← eq, initial]
  obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope C (fun z => -u z) pos cont der
  rw [initial, sub_zero, sub_zero] at slope
  have hd := (eq_div_iff pos.ne').mp slope
  rw [← hd, abs_mul, abs_neg, abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right (bound s hs) ht

/-- An exposure only needs the mean elapsed time to convert a uniform electric
boundary-pairing rate limit to a pressure tolerance. -/
theorem exposure_pairing {T : Type*} [MeasurableSpace T] (η : Measure T)
    {clock pair : T → ℝ} {L : ℝ} (hc : Integrable clock η) (hp : Integrable pair η)
    (drift : ∀ᵐ t ∂η, |pair t| ≤ L * clock t) :
    |∫ t, pair t ∂η| ≤ L * ∫ t, clock t ∂η := by
  have bound := integral_mono_ae hp.abs (hc.const_mul L) drift
  rw [integral_const_mul] at bound
  exact (@abs_integral_le_integral_abs _ _ η pair).trans bound

/-- With exact pressure, traction and force balance, a uniform exposure from
0 to 1.5 s would require an electric boundary-pairing rate exceeding this
calibration threshold in T²/s. -/
theorem full_gate_rate {μ L : ℝ} (permeability : 1.25e-6 ≤ μ)
    (need : 832413.8 < L * 0.75 / μ) : 1.387 < L := by
  have hm : 0 < μ := by linarith
  have h := (lt_div_iff₀ hm).mp need
  linarith only [h, permeability]

/-- Fluctuations cannot lower the measured magnetic energy below the energy
of the time-averaged field. The Hilbert norm may itself be a spatial RMS. -/
theorem mean_field_energy {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : Measure T) [IsProbabilityMeasure η] {field : T → E}
    (hf : Integrable field η) (energy : Integrable (fun t => ‖field t‖ ^ 2) η) :
    ‖∫ t, field t ∂η‖ ^ 2 ≤ ∫ t, ‖field t‖ ^ 2 ∂η := by
  let b := ∫ t, field t ∂η
  have step (t : T) : 2 * ⟪b, field t⟫ - ‖b‖ ^ 2 ≤ ‖field t‖ ^ 2 := by
    nlinarith only [norm_sub_sq_real b (field t), sq_nonneg ‖b - field t‖]
  have hinner : Integrable (fun t => ⟪b, field t⟫) η := hf.const_inner b
  have hi : Integrable (fun t => 2 * ⟪b, field t⟫) η := hinner.const_mul 2
  have lower := integral_mono (hi.sub (integrable_const (‖b‖ ^ 2))) energy step
  change (∫ t, 2 * ⟪b, field t⟫ - ‖b‖ ^ 2 ∂η) ≤ _ at lower
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_inner hf,
    integral_const, probReal_univ, one_smul] at lower
  change 2 * ⟪b, b⟫ - ‖b‖ ^ 2 ≤ _ at lower
  rw [real_inner_self_eq_norm_sq] at lower
  dsimp [b] at lower
  linarith

/-- With measured pressure and traction, the full scalar virial bounds the
fitted field's actual second moment. This version also prices a signed error
in the volume-mean pressure and the cut work in a joint measurement budget. -/
theorem fitted_energy_deficit {μ pc measured fitted fieldSq guideSq work : ℝ}
    (hm : 0 < μ) (cold : pc ≤ 0.001) (hot : 430885 * (0.65 / 0.81) ^ 2 ≤ measured)
    (virial : μ * work = 3 * μ * (fitted - pc) + (fieldSq - guideSq) / 2) :
    2 * μ * (832413.8 - 3 * |measured - fitted| - |work|) < guideSq - fieldSq := by
  have bill : 832413.8 < 3 * (measured - pc) := by linarith only [cold, hot]
  have h : 832413.8 - 3 * |measured - fitted| - |work| < 3 * (fitted - pc) - work := by
    linarith only [bill, le_abs_self (measured - fitted), le_abs_self work]
  nlinarith only [mul_lt_mul_of_pos_left h hm, virial]

/-- Even the mean fitted field must move by more than 204.1 mT. The physical
field may fluctuate arbitrarily provided Faraday's pairing stays zero. The
fit uses the true signed pressure and cut traction in its full virial. -/
theorem mean_field_separation {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : Measure T) [IsProbabilityMeasure η] {μ : ℝ} (permeability : 1.25e-6 ≤ μ)
    {H : E} (guide : ‖H‖ ≤ 5.2) {actual fitted : T → E} (ha : Integrable actual η)
    (hf : Integrable fitted η) (he : Integrable (fun t => ‖fitted t‖ ^ 2) η)
    (shield : ∀ᵐ t ∂η, ⟪H, actual t⟫ = ‖H‖ ^ 2)
    (virial : 2 * μ * 832413.8 < ‖H‖ ^ 2 - ∫ t, ‖fitted t‖ ^ 2 ∂η) :
    0.2041 < ‖(∫ t, actual t ∂η) - ∫ t, fitted t ∂η‖ := by
  let A := ∫ t, actual t ∂η
  let F := ∫ t, fitted t ∂η
  have pair := integral_congr_ae shield
  rw [integral_inner ha, integral_const, probReal_univ, one_smul] at pair
  change ⟪H, A⟫ = ‖H‖ ^ 2 at pair
  have ge : ‖H‖ ≤ ‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [norm_sub_sq_real H A, pair, sq_nonneg ‖H - A‖]
  have bill := mean_field_energy η hf he
  change ‖F‖ ^ 2 ≤ _ at bill
  have above : ‖F‖ < ‖H‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [virial, bill, permeability]
  by_contra! close
  change ‖A - F‖ ≤ 0.2041 at close
  have gap : ‖H‖ - ‖F‖ ≤ 0.2041 := by linarith only [ge, norm_sub_norm_le A F, close]
  have monotone := mul_nonneg (sub_nonneg.mpr gap)
    (show 0 ≤ 10.4 - 0.2041 - (‖H‖ - ‖F‖) by linarith only [gap])
  have scale := mul_nonneg (sub_nonneg.mpr guide) (sub_nonneg.mpr above.le)
  nlinarith only [virial, bill, permeability, monotone, scale]

/-- Time-resolved, volume-normalized readings for one fitted state on one
exposure. The field energy is the nonnegative departure from the reference. -/
structure CutFit {T : Type*} [MeasurableSpace T] (η : Measure T) where
  pressure : T → ℝ
  energy : T → ℝ
  pairing : T → ℝ
  traction : T → ℝ
  pressure_int : Integrable pressure η
  energy_int : Integrable energy η
  pairing_int : Integrable pairing η
  traction_int : Integrable traction η
  energy_nonneg : 0 ≤ᵐ[η] energy

/-- At a fixed admissible input, this one preparation passes its species and
absorbed-gain requirements and fails the common-witness robust contract.
A fitted equilibrium is only asked to pass the signed *average* dilation
test. The three calibrated discrepancy allowances may trade against each other. -/
theorem fixed_pulse_verdict {D Θ W T : Type*} [MeasurableSpace T]
    (η : Measure T) [IsProbabilityMeasure η]
    {V : NNReal} {m : ProtectedPulsePerformance.Measurements}
    (physical : ProtectedPulsePerformance.PhysicalInputs V m)
    (c : Bridge.DesignContracts D Θ W) (kinetics : D → Θ → W → Contract.PulseKinetics 1.5)
    (realizes : D → Θ → W → Contract.PulseHistory 1.5 → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (fixed : ∀ w h, realizes d θ w h → h = ProtectedPulsePerformance.history m)
    {μ pc : ℝ} (hm : 0 < μ) (cold : pc ≤ 0.001)
    (observed : T → ℝ) (ho : Integrable observed η)
    (hot : ∀ᵐ t ∂η, 430885 * (0.65 / 0.81) ^ 2 ≤ observed t)
    (fit : W → CutFit η)
    (equilibrium : ∀ w, c.equilibrium d θ w →
      (∫ t, traceResidual μ pc ((fit w).pressure t) ((fit w).energy t)
        ((fit w).pairing t) ((fit w).traction t) ∂η) = 0)
    (readings : ∀ w, realizes d θ w (ProtectedPulsePerformance.history m) →
      3 * (∫ t, |observed t - (fit w).pressure t| ∂η) +
      |∫ t, (fit w).traction t ∂η| + |∫ t, (fit w).pairing t ∂η| / μ ≤ 832413.8) :
    Contract.FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V)
        (ProtectedPulsePerformance.history m) ∧
      ¬ Bridge.RobustDesign
        (c.withFinitePulse (fun _ _ => ProtectedPulsePerformance.operatingPoint V)
          kinetics realizes) d U := by
  refine ⟨ProtectedPulsePerformance.performance physical, ?_⟩
  intro accepted
  obtain ⟨w, h, eqn, _, realized, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c
      (fun _ _ => ProtectedPulsePerformance.operatingPoint V) kinetics realizes d U).mp
        accepted θ admissible
  have actual := fixed w h realized
  subst h
  have cost := exposure_fit_budget η hm cold ho (fit w).pressure_int (fit w).energy_int
    (fit w).pairing_int (fit w).traction_int hot
  rw [equilibrium w eqn, abs_zero, add_zero] at cost
  linarith only [cost, integral_nonneg_of_ae (fit w).energy_nonneg, readings w realized]

end PlasmaLean.Design.FixedPulseVerdict
