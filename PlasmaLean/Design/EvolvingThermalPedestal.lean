/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ProtectedPulsePerformance
public import PlasmaLean.Design.ReflectedThermalPedestal
public import PlasmaLean.Design.ShieldedPulseEquilibrium
public import PlasmaLean.Design.TiltedKineticPulse
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# A curved ordinary-current pedestal with an isolated reacting core

The two independent length choices smooth a planar thermal front into a
divergence-free toroidal field. The companion manuscript establishes the
local Vlasov–Maxwell comparison. The fuel estimates use survival relative to
the real thermal spectrum and count only the selected physical binary events.
-/

public section
noncomputable section
namespace PlasmaLean.Design.EvolvingThermalPedestal

open MeasureTheory Set Contract

/-- First widen the potential cutoff, then dilate the surface, to bound
both the taper derivative and the curvature term. The constants may depend
on the chosen operating time and reference shape. -/
theorem choose_scales {a b c err : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (he : 0 < err) :
    ∃ R : ℝ, 0 < R ∧ ∀ D : ℝ, 0 < D →
      2 * c * (|b| + R ^ 2) / err < D →
      c * (a / R + (|b| + R ^ 2) / D) < err := by
  refine ⟨2 * c * a / err + 1, by positivity, ?_⟩
  intro D hD hscale
  have hR : 0 < 2 * c * a / err + 1 := by positivity
  have first : c * (a / (2 * c * a / err + 1)) < err / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hR]
    field_simp
    nlinarith
  have second : c * ((|b| + (2 * c * a / err + 1) ^ 2) / D) < err / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hD]
    have := (div_lt_iff₀ he).mp hscale
    linarith
  linarith only [first, second, mul_add c (a / (2 * c * a / err + 1))
    ((|b| + (2 * c * a / err + 1) ^ 2) / D)]

/-- A positive directional current in a frozen slab survives local
weighted kinetic comparison throughout the pulse. -/
theorem current_survives {frozen actual tol : ℝ} (hot : 2 * tol < -frozen)
    (close : |actual - frozen| ≤ tol) : actual < 0 := by
  linarith only [(abs_le.mp close).2, hot, (abs_nonneg _).trans close]

/-- The clipped parent distribution loses at most 13.5% of its initial
value at any momentum at the nominal gate. -/
theorem survival {hazard : ℝ} (hi : hazard ≤ 0.09 * 1.5) :
    0.865 ≤ Real.exp (-hazard) := by linarith only [Real.add_one_le_exp (-hazard), hi]

/-- A quadratic majorant pays for losing only the momenta above the
pressure-temperature test. This pointwise inequality allows selective removal. -/
theorem selective_loss (q w : ℝ) (lo : 0.865 ≤ w) (hi : w ≤ 1) :
    (1 - w) * (q - 20.625) ≤ 0.135 * (q - 0.625) ^ 2 / 80 := by
  by_cases below : q ≤ 20.625
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans (by positivity)
  · have atten := mul_le_mul_of_nonneg_right (show 1 - w ≤ 0.135 by linarith)
      (by linarith : 0 ≤ q - 20.625)
    nlinarith only [atten, sq_nonneg (q - 40.625)]

/-- Integrating the one-sided loss proves a 13.75 keV lower pressure
temperature for each surviving fuel, even without collisional refresh.
The measured half-trace is normalized per initially loaded ion. -/
theorem survivor_temperature {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (q w : X → ℝ)
    (iq : Integrable q μ) (iw : Integrable w μ)
    (iqw : Integrable (fun x => q x * w x) μ) (iq₂ : Integrable (fun x => q x ^ 2) μ)
    (avg : ∫ x, q x ∂μ = 22.5) (square : ∫ x, q x ^ 2 ∂μ ≤ 843.75)
    (band : ∀ᵐ x ∂μ, w x ∈ Icc (0.865 : ℝ) 1) :
    20.625 * (∫ x, w x ∂μ) < ∫ x, q x * w x ∂μ := by
  let l := fun x => q x - q x * w x - 20.625 + 20.625 * w x
  let u := fun x => (0.135 / 80 : ℝ) *
    (q x ^ 2 - 1.25 * q x + 0.390625)
  have il : Integrable l μ := ((iq.sub iqw).sub (integrable_const _)).add (iw.const_mul _)
  have iu : Integrable u μ := ((iq₂.sub (iq.const_mul _)).add (integrable_const _)).const_mul _
  have cmp := integral_mono_ae il iu (show l ≤ᵐ[μ] u from by
    filter_upwards [band] with x hx
    dsimp [l, u]
    linarith only [selective_loss (q x) (w x) hx.1 hx.2])
  dsimp [l, u] at cmp
  have h₁ := integral_add ((iq.sub iqw).sub (integrable_const (20.625 : ℝ)))
    (iw.const_mul (20.625 : ℝ))
  have h₂ := integral_sub (iq.sub iqw) (integrable_const (20.625 : ℝ))
  have h₃ := integral_sub iq iqw
  have h₄ := integral_add (iq₂.sub (iq.const_mul (1.25 : ℝ)))
    (integrable_const (0.390625 : ℝ))
  have h₅ := integral_sub iq₂ (iq.const_mul (1.25 : ℝ))
  simp only [Pi.sub_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, integral_const_mul, integral_const_mul, h₄, h₅, integral_const_mul] at cmp
  simp only [integral_const, probReal_univ, one_smul] at cmp
  linarith only [cmp, square, avg]

/-- At the gate it suffices to bound startup on the enlarged 0.72-radius
hot region, including the retuned profiles and all carrier populations. -/
theorem startup_and_gain {startup fusion : ℝ}
    (cost : startup ≤ 95 * 0.72 ^ 2) (release : 17500 * 0.0121 * 0.65 ^ 2 ≤ fusion) :
    startup < 94 * 0.75 ^ 2 ∧ 1.69 * startup < fusion := by constructor <;> linarith

/-- An integration-by-parts upper bound on a single hot electron's mean
relativistic kinetic energy. Ions with the same temperature have a larger mass. -/
theorem hot_electron_mean {mean θ mass : ℝ} (hm : 510.9 ≤ mass)
    (hθ : θ ≤ 15.000001) (θpos : 0 ≤ θ)
    (ibp : 4 * mass * (mean - 1.5 * θ) ≤ 3 * θ * (mean + θ)) :
    mean < 23.36 := by
  by_contra! bad
  have a := mul_le_mul_of_nonneg_right hm (show 0 ≤ mean - 1.5 * θ by linarith)
  have b := mul_le_mul_of_nonneg_right hθ (show 0 ≤ mean + θ by linarith)
  nlinarith only [a, b, ibp, bad, hθ]

/-- A conservative bound on the scalar-pressure increment per retained
collisionless reaction, in keV times event density. -/
theorem event_stress {alpha parents increment : ℝ}
    (birth : 3750 * alpha ≥ 103.6 ^ 2) (removed : parents ≤ 800)
    (net : 3 * increment = 1000 * alpha - parents) :
    600 < increment := by linarith

/-- The observed radius-0.65 core and the radius-0.665 traction collar
give a pressure excess even assigning zero scalar pressure in between. -/
theorem gate_excess {mean exterior : ℝ}
    (core : (480652.9902 + 5e19 * 0.0121 * 600 * 1.602176634e-16) * 0.65 ^ 2
      ≤ mean * 0.665 ^ 2) (outer : exterior ≤ 480653) :
    34000 < mean - exterior := by linarith

/-- Magnetic energy cannot offset the pressure rise when its pairing
with the vacuum guide vanishes. A compactly supported Faraday change
furnishes that pairing on the actual observation region. -/
theorem no_gate_balance {mean exterior excess pairing square μ : ℝ}
    (hot : exterior < mean) (permeability : 0 < μ) (orthogonal : pairing = 0)
    (nonneg : 0 ≤ square) (field : excess = 2 * pairing + square) :
    3 * (mean - exterior) + excess / (2 * μ) ≠ 0 := by
  have pos : 0 ≤ excess / (2 * μ) := div_nonneg (by linarith) (by positivity)
  linarith

/-- On the actual deuteron's projection band, integrate its signed stress
moment. Auxiliary tritons enter only through the convolution density contrast. -/
theorem deuteron_band_gap (density contrast : ℝ → ℝ) {pressure : ℝ}
    (integrable : IntervalIntegrable (fun y => y * density y * contrast y) volume 0.025 0.034)
    (deuterons : ∀ y ∈ Icc (0.025 : ℝ) 0.034, 0.8 ≤ density y)
    (weighted : ∀ y ∈ Icc (0.025 : ℝ) 0.034, 0.12 * 0.57 / (2 * 0.037) ≤ contrast y)
    (actual : (1e20 * 15 * 1.602176634e-16) *
      (∫ y in (0.025 : ℝ)..0.034, y * density y * contrast y) ≤ 3 * pressure) :
    13 < pressure := by
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0.025 : ℝ) ≤ 0.034)
    (intervalIntegrable_const (c := (0.025 * 0.8 * 0.92 : ℝ))) integrable
    (fun y hy => mul_le_mul
      (mul_le_mul hy.1 (deuterons y hy) (by norm_num) (by linarith [hy.1]))
      (show 0.92 ≤ contrast y by linarith [weighted y hy])
      (by norm_num) (mul_nonneg (by linarith [hy.1]) (by linarith [deuterons y hy])))
  rw [intervalIntegral.integral_const] at bound
  norm_num at bound
  linarith only [actual, bound]

/-- A four-pascal finite-time comparison on all faces of a fixed box cannot
balance the D/e reference's end discrepancy, including before any products form. -/
theorem thermal_prism_obstruction {gap thickness width : ℝ} (h : 13 < gap)
    (hw : 0 < width) (aspect : 4 * thickness ≤ width) :
    ¬ gap ≤ (2 + 4 * thickness / width) * 4 := by
  have fraction : 4 * thickness / width ≤ 1 := (div_le_iff₀ hw).2 (by simpa using aspect)
  linarith

/-- The signed normal force per unit end area persists after integration
over any operating subinterval, including a short averaging window. -/
theorem impulse_on_interval {force : ℝ → ℝ} {a b gap : ℝ}
    (order : a ≤ b) (integrable : IntervalIntegrable force volume a b)
    (faces : ∀ t ∈ Icc a b, gap - 3 ≤ force t) (reference : 13 < gap) :
    10 * (b - a) ≤ ∫ t in a..b, force t := by
  have h := intervalIntegral.integral_mono_on order
    (intervalIntegrable_const (c := (10 : ℝ))) integrable
    (fun t ht => show 10 ≤ force t by linarith only [faces t ht, reference])
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h


/-- Combine the native finite-pulse contract and the independent force-balance
obstruction for its measured pressure and magnetic-energy data. -/
theorem performance_and_obstruction {V : NNReal} {m : ProtectedPulsePerformance.Measurements}
    (pulse : ProtectedPulsePerformance.PhysicalInputs V m)
    {mean exterior excess pairing square μ : ℝ}
    (hot : exterior < mean) (permeability : 0 < μ) (orthogonal : pairing = 0)
    (nonneg : 0 ≤ square) (field : excess = 2 * pairing + square) :
    FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V)
        (ProtectedPulsePerformance.history m) ∧
      3 * (mean - exterior) + excess / (2 * μ) ≠ 0 :=
  ⟨ProtectedPulsePerformance.performance pulse,
    no_gate_balance hot permeability orthogonal nonneg field⟩

/-- Integrated normal component of the momentum flux on a rectangular
physical probe. The three signed terms are its three pairs of opposite faces. -/
@[expose] def prismFlux (a b : Fin 3 → ℝ) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y) i) -
     (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y) i))

/-- A smooth physical stress row with zero divergence has exactly zero
resultant on these six faces. -/
theorem prism_flux_zero (a b : Fin 3 → ℝ) (order : a ≤ b)
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (dF : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (cont : ContinuousOn F (Icc a b))
    (der : ∀ x ∈ (Set.pi univ fun i => Ioo (a i) (b i)), HasFDerivAt F (dF x) x)
    (balance : ∀ x ∈ Icc a b, ∑ i : Fin 3, dF x (Pi.single i 1) i = 0) :
    prismFlux a b F = 0 := by
  let div := fun x => ∑ i : Fin 3, dF x (Pi.single i 1) i
  have ae : div =ᵐ[volume.restrict (Icc a b)] (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall balance)
  have integ : IntegrableOn div (Icc a b) := (integrable_zero _ _ _).congr ae.symm
  have h := integral_divergence_of_hasFDerivAt_off_countable a b order F dF ∅
    Set.countable_empty cont (fun x hx => der x hx.1) integ
  change (∫ x in Icc a b, div x) = prismFlux a b F at h
  rw [← h, integral_congr_ae ae, integral_zero]

/-- The common-equilibrium interface fails if a physically realized history
has a positive measured resultant on a probe where that very equilibrium
requires a divergence-free scalar stress. -/
theorem no_robust_pedestal {D Θ E : Type*} {V : NNReal} (c : Bridge.DesignContracts D Θ E)
    (kinetics : D → Θ → E → PulseKinetics 1.5)
    (realizes : D → Θ → E → PulseHistory 1.5 → Prop)
    (design : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (a b : Fin 3 → ℝ) (order : a ≤ b)
    (row : E → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (dRow : E → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (cont : ∀ e, ContinuousOn (row e) (Icc a b))
    (smooth : ∀ e x, x ∈ (Set.pi univ fun i => Ioo (a i) (b i)) →
      HasFDerivAt (row e) (dRow e x) x)
    (equilibrium : ∀ e, c.equilibrium design θ e → ∀ x ∈ Icc a b,
      ∑ i : Fin 3, dRow e x (Pi.single i 1) i = 0)
    (measured : ∀ e h, realizes design θ e h → 0 < prismFlux a b (row e)) :
    ¬ Bridge.RobustDesign (c.withFinitePulse (fun _ _ =>
      ProtectedPulsePerformance.operatingPoint V) kinetics realizes) design U := by
  intro robust
  obtain ⟨e, h, he, _, same, _, _, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c
      (fun _ _ => ProtectedPulsePerformance.operatingPoint V) kinetics realizes design U).mp
        robust θ admissible
  exact (measured e h same).ne' (prism_flux_zero a b order (row e) (dRow e) (cont e)
    (smooth e) (equilibrium e he))


end PlasmaLean.Design.EvolvingThermalPedestal
