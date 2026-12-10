/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PlasmaLean.Theory.Contract.FinitePulse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! # Charge rigidity of locally isotropic spectra on a finite pulse

Reversing momentum at fixed speed extracts the spatial transport of each energy shell.
Momentum integration by parts gives a susceptibility of positive sign even for
nonmonotone spectra. Gauss's law with a constant boundary charge trace then tests
the electric field and the spatial charge fluctuations on the same state. -/

public section
noncomputable section
namespace PlasmaLean.Kinetic.IsotropicChargeRigidity
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Opposite directions at one speed eliminate every momentum-even source, including
an arbitrary time derivative of a locally isotropic spectrum. -/
theorem odd_transport {speed time source gradient force : ℝ} (hs : 0 < speed)
    (forward : time + speed * (gradient + force) = source)
    (backward : time - speed * (gradient + force) = source) : gradient = -force := by
  have zero : speed * (gradient + force) = 0 := by linarith
  linarith only [(mul_eq_zero.mp zero).resolve_left hs.ne']

/-- The upper endpoint term matters for a measured, truncated momentum band.
Taking the full spectrum requires its decay at infinity. -/
theorem radial_band {cut : ℝ} (e slope f df : ℝ → ℝ)
    (hw : ∀ r, HasDerivAt (fun p => p * e p) (slope r) r)
    (hf : ∀ r, HasDerivAt f (df r) r) (hwi : IntervalIntegrable slope volume 0 cut)
    (hfi : IntervalIntegrable df volume 0 cut) :
    -(∫ r in 0..cut, r * e r * df r) =
      (∫ r in 0..cut, slope r * f r) - cut * e cut * f cut := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun p => p * e p) (u' := slope) (v := f) (v' := df)
    (continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    (fun x _ => hw x) (fun x _ => hf x) hwi hfi
  simpa only [zero_mul, sub_zero, neg_sub] using congrArg Neg.neg h

/-- The radial integration-by-parts weight is increasing even at the rest momentum. -/
theorem radial_weight_derivative {m : ℝ} (hm : 0 < m) (p : ℝ) :
    HasDerivAt (fun r : ℝ => r * Real.sqrt (m ^ 2 + r ^ 2))
      (Real.sqrt (m ^ 2 + p ^ 2) + p ^ 2 / Real.sqrt (m ^ 2 + p ^ 2)) p := by
  have base : 0 < m ^ 2 + p ^ 2 := by positivity
  have h := ((hasDerivAt_pow 2 p).const_add (m ^ 2)).sqrt base.ne'
  convert (hasDerivAt_id p).mul h using 1
  · rfl
  · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, one_mul]
    field_simp [Real.sqrt_ne_zero'.mpr base]

/-- For r=|p|c, e is total particle energy and K=e−m. The radial weight
d(r e)/dr exceeds r²/(2K). This gives an energy-based lower susceptibility. -/
theorem radial_weight {r e m : ℝ} (he : 0 < e) (hk : 0 < e - m)
    (shell : r ^ 2 = (e - m) * (e + m)) :
    r ^ 2 / (2 * (e - m)) ≤ e + r ^ 2 / e := by
  have h : r ^ 2 / (2 * (e - m)) = (e + m) / 2 := by
    apply (div_eq_iff (by positivity : (2 : ℝ) * (e - m) ≠ 0)).mpr
    linarith only [shell]
  rw [h]
  linarith only [hk, div_nonneg (sq_nonneg r) he.le]

/-- A tangent-line bound eliminates the reciprocal kinetic energy in the susceptibility
estimate. It can be integrated without assuming a finite inverse-energy moment. -/
theorem susceptibility_tangent {K κ g slope : ℝ} (hK : 0 < K) (hg : 0 ≤ g)
    (hr : g ≤ 2 * K * slope) : (2 * κ - K) * g ≤ 2 * κ ^ 2 * slope := by
  apply le_of_mul_le_mul_left (a := K) _ hK
  nlinarith only [mul_nonneg (sq_nonneg (K - κ)) hg, mul_le_mul_of_nonneg_left hr (sq_nonneg κ)]

/-- A finite mean kinetic energy bounds the response from below for arbitrary nonnegative
isotropic spectra. The measure contains the nonnegative phase density, g the radial weight. -/
theorem susceptibility_mean_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K g slope : X → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (pointwise : ∀ᵐ x ∂μ, 0 < K x ∧ 0 ≤ g x ∧ g x ≤ 2 * K x * slope x)
    (hg : Integrable g μ) (he : Integrable (fun x => K x * g x) μ) (hs : Integrable slope μ)
    (mean : (∫ x, K x * g x ∂μ) = κ * ∫ x, g x ∂μ) :
    (∫ x, g x ∂μ) ≤ 2 * κ * ∫ x, slope x ∂μ := by
  have price : ∀ᵐ x ∂μ, (2 * κ) * g x - K x * g x ≤ (2 * κ ^ 2) * slope x := by
    filter_upwards [pointwise] with x hx
    rw [← sub_mul]
    exact susceptibility_tangent hx.1 hx.2.1 hx.2.2
  have h := integral_mono_ae ((hg.const_mul (2 * κ)).sub he) (hs.const_mul (2 * κ ^ 2)) price
  change (∫ x, (2 * κ) * g x - K x * g x ∂μ) ≤ (∫ x, (2 * κ ^ 2) * slope x ∂μ) at h
  rw [integral_sub (hg.const_mul _) he, integral_const_mul, integral_const_mul, mean] at h
  apply le_of_mul_le_mul_left (a := κ) _ hκ
  linarith only [h]

/-- Convert charge-weighted spatial density derivatives into the positive susceptibility
times the electric component in an arbitrary spatial direction. -/
theorem charge_gradient {ι : Type*} [Fintype ι] (q susceptibility derivative : ι → ℝ)
    (field : ℝ) (law : ∀ i, derivative i = q i * field * susceptibility i) :
    ∑ i, q i * derivative i = (∑ i, q i ^ 2 * susceptibility i) * field := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [law]; ring

/-- Test the weak Gauss equation with the volume charge minus its constant boundary trace.
The identity includes nonzero net charge. Units are handled by the positive permittivity. -/
theorem gauss_charge_identity {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (ρ χ : X → ℝ) (field grad : X → E) {wall ε : ℝ}
    (hρ : Integrable ρ μ) (hρ₂ : Integrable (fun x => ρ x ^ 2) μ)
    (odd : ∀ᵐ x ∂μ, grad x = χ x • field x)
    (gauss : ε * (∫ x, ⟪grad x, field x⟫ ∂μ) = -(∫ x, ρ x * (ρ x - wall) ∂μ)) :
    ε * (∫ x, χ x * ‖field x‖ ^ 2 ∂μ) + (∫ x, ρ x ^ 2 ∂μ) = wall * ∫ x, ρ x ∂μ := by
  have pairing : (fun x => ⟪grad x, field x⟫) =ᵐ[μ] (fun x => χ x * ‖field x‖ ^ 2) := by
    filter_upwards [odd] with x hx
    rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [integral_congr_ae pairing] at gauss
  simp_rw [show ∀ x, ρ x * (ρ x - wall) = ρ x ^ 2 - wall * ρ x from fun x => by ring] at gauss
  rw [integral_sub hρ₂ (hρ.const_mul wall), integral_const_mul] at gauss
  linarith only [gauss]

/-- Zero net charge in the vessel forces the field and the charge density to vanish.
The positive susceptibility is needed only where the field is to be identified. -/
theorem neutral_rigidity {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (ρ χ : X → ℝ) (field : X → E) {ε wall : ℝ} (he : 0 < ε)
    (hs : ∀ᵐ x ∂μ, 0 < χ x) (neutral : (∫ x, ρ x ∂μ) = 0)
    (hr : Integrable (fun x => ρ x ^ 2) μ) (hi : Integrable (fun x => χ x * ‖field x‖ ^ 2) μ)
    (identity : ε * (∫ x, χ x * ‖field x‖ ^ 2 ∂μ) + (∫ x, ρ x ^ 2 ∂μ) = wall * ∫ x, ρ x ∂μ) :
    ∀ᵐ x ∂μ, field x = 0 ∧ ρ x = 0 := by
  have sign : 0 ≤ᵐ[μ] fun x => χ x * ‖field x‖ ^ 2 :=
    hs.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)
  have hzero : (∫ x, χ x * ‖field x‖ ^ 2 ∂μ) = 0 ∧ (∫ x, ρ x ^ 2 ∂μ) = 0 := by
    rw [neutral, mul_zero] at identity
    have hv := integral_nonneg_of_ae sign
    have hp := integral_nonneg (μ := μ) (fun x => sq_nonneg (ρ x))
    constructor
    · by_contra! h
      linarith only [identity, hp, mul_pos he (lt_of_le_of_ne hv (Ne.symm h))]
    · linarith only [identity, hp, mul_nonneg he.le hv]
  have hf := (integral_eq_zero_iff_of_nonneg_ae sign hi).mp hzero.1
  have hc := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (ρ x)) hr).mp hzero.2
  filter_upwards [hs, hf, hc] with x hx fx px
  change χ x * ‖field x‖ ^ 2 = 0 at fx
  change ρ x ^ 2 = 0 at px
  have fnorm := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp
    ((mul_eq_zero.mp fx).resolve_left hx.ne')
  exact ⟨norm_eq_zero.mp fnorm, (pow_eq_zero_iff (by norm_num)).mp px⟩

/-- The pointwise electric conclusion for a regular plasma gives spatial constancy at each
positive momentum radius on any connected filled region. No single global energy ansatz enters. -/
theorem spectrum_between {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} (hD : IsOpen D) (hc : IsPreconnected D) (field : E → E)
    (f coeff : E → ℝ → ℝ) (r : ℝ) (hd : DifferentiableOn ℝ (f · r) D)
    (zero : ∀ x ∈ D, field x = 0)
    (odd : ∀ x ∈ D, ∀ v, fderiv ℝ (f · r) x v = coeff x r * ⟪field x, v⟫)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : f x r = f y r := by
  apply hD.is_const_of_fderiv_eq_zero hc hd _ hx hy
  intro z hz
  ext v
  simp [odd z hz, zero z hz]

/-- Continuity upgrades the measured a.e. conclusion on an open gas region to the
pointwise field used in the shell-gradient equation. -/
theorem field_on_open_gas {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) [μ.IsOpenPosMeasure] {D : Set X}
    (hD : IsOpen D) (field : X → E) (hc : ContinuousOn field D)
    (hz : field =ᵐ[μ.restrict D] 0) : ∀ x ∈ D, field x = 0 := by
  exact Measure.eqOn_of_ae_eq hz hc continuousOn_const
    (by simpa only [hD.interior_eq] using (subset_closure : D ⊆ closure D))

/-- On a neutral, connected open gas region, the weak Gauss law and the two odd
transport identities imply equality of the same spectral shell at any two positions. -/
theorem neutral_shell_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] {D : Set E}
    (hD : IsOpen D) (hc : IsPreconnected D) (ρ χ : E → ℝ) (field grad : E → E)
    (f coeff : E → ℝ → ℝ) (r : ℝ) {ε wall : ℝ} (he : 0 < ε)
    (hf : ContinuousOn field D) (hd : DifferentiableOn ℝ (f · r) D)
    (hρ : Integrable ρ (μ.restrict D)) (hρ₂ : Integrable (fun x => ρ x ^ 2) (μ.restrict D))
    (hi : Integrable (fun x => χ x * ‖field x‖ ^ 2) (μ.restrict D))
    (hχ : ∀ᵐ x ∂μ.restrict D, 0 < χ x) (neutral : (∫ x in D, ρ x ∂μ) = 0)
    (charge : ∀ᵐ x ∂μ.restrict D, grad x = χ x • field x)
    (gauss : ε * (∫ x in D, ⟪grad x, field x⟫ ∂μ) = -(∫ x in D, ρ x * (ρ x - wall) ∂μ))
    (odd : ∀ x ∈ D, ∀ v, fderiv ℝ (f · r) x v = coeff x r * ⟪field x, v⟫)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) : f x r = f y r := by
  have energy := gauss_charge_identity (μ.restrict D) ρ χ field grad hρ hρ₂ charge gauss
  have zero := neutral_rigidity (μ.restrict D) ρ χ field he hχ neutral hρ₂ hi energy
  have hz := field_on_open_gas μ hD field hf (zero.mono fun _ h => h.1)
  exact spectrum_between hD hc field f coeff r hd hz odd hx hy

/-- A continuous gas-side trace of spatially constant shells gives the same measured
temperature at the wall and the core. The moment map uses the same species and convention
at both points. A strictly cooler edge then excludes the finite-pulse operating point. -/
theorem no_pulse_of_uniform_shells {X M : Type*} [TopologicalSpace X] {D : Set X}
    {x y : X} (hy : y ∈ closure D) (F : X → M → ℝ)
    (hc : ∀ m, ContinuousOn (F · m) (closure D))
    (uniform : ∀ m, ∀ z ∈ D, F z m = F x m) (temperature : (M → ℝ) → ℝ)
    {s : Contract.PulseSpec} {h : Contract.PulseHistory s.duration} (i : Contract.PulseSpecies)
    {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) s.coreRadius.val) (ht : t ∈ Icc 0 s.duration)
    (contrast : (s.edgeLimit i : ℝ) < (s.temperatureFloor i r t).val)
    (core : ((h.volume r).species i).temperature t = temperature (F x))
    (edge : ((h.volume 1).species i).temperature t = temperature (F y)) :
    ¬ Contract.FinitePulsePerformance s h := by
  have same : F y = F x := by
    funext m
    have eq : EqOn (F · m) (fun _ => F x m) D := fun z hz => uniform m z hz
    exact eq.of_subset_closure (hc m) continuousOn_const subset_closure Subset.rfl hy
  exact Contract.not_performance_of_equal_temperature i hr ht contrast (by rw [core, edge, same])

/-- Pointwise dual-norm cost for an imperfect charge-gradient identity. -/
theorem weighted_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {χ : ℝ} (hs : 0 < χ) (error field : E) :
    -2 * ⟪error, field⟫ ≤ χ * ‖field‖ ^ 2 + ‖error‖ ^ 2 / χ := by
  have lower := (abs_le.mp (abs_real_inner_le_norm error field)).1
  apply le_of_mul_le_mul_right (a := χ) _ hs
  rw [add_mul, div_mul_cancel₀ _ hs.ne']
  nlinarith only [mul_le_mul_of_nonneg_right lower hs.le, sq_nonneg (χ * ‖field‖ - ‖error‖)]

/-- Allow an error in the odd streaming law. The measured boundary pairing and the
dual weighted squared error pay for the weighted field and the square of charge. -/
theorem defect_budget {electric charge boundary residual pairing : ℝ}
    (green : electric + charge = boundary - pairing)
    (young : -2 * pairing ≤ electric + residual) :
    electric + 2 * charge ≤ 2 * boundary + residual := by linarith

end PlasmaLean.Kinetic.IsotropicChargeRigidity
