/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.PressureLayerLip
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Surface flux tests for smooth scalar-pressure layers

A magnetic field and its Ampère current are tangent to regular pressure
leaves. A field tangent on a band of parallel leaves has zero surface flux
against every test gradient. For warped leaves, the normal spacing multiplies
the field in this identity. Here the surface measure and test gradient can
be those of any particular embedded leaf. The geometric reductions to the
weak flux test are supplied by the caller.
-/

public section
noncomputable section
namespace PlasmaLean.Equilibrium.PressureLeafHodge

open Fields Contract Kinetic MeasureTheory
open scoped RealInnerProductSpace

/-- At a point of nonzero pressure slope the actual force law makes both
the magnetic field and the Ampère current tangent to the pressure leaf. -/
theorem regular_leaf_tangency {μ : ℝ} {B : Space → Space} {p : Space → ℝ}
    {Ω : Set Space} {x n : Space} {slope : ℝ}
    (h : VacuumPressure.BalanceOn μ B p Ω) (hx : x ∈ Ω)
    (hs : slope ≠ 0) (hn : gradient p x = slope • n) :
    ⟪B x, n⟫ = 0 ∧ ⟪ampereCurrent μ B x, n⟫ = 0 := by
  have force := (h.hasGradientAt x hx).gradient.symm.trans hn
  have hB := inner_cross_self' (ampereCurrent μ B x) (B x)
  have hJ := inner_cross_self (ampereCurrent μ B x) (B x)
  rw [force, real_inner_smul_right] at hB hJ
  exact ⟨(mul_eq_zero.mp hB).resolve_left hs, (mul_eq_zero.mp hJ).resolve_left hs⟩

/-- In a foliation chart the divergence numerators are the tangential
divergence and the normal derivative of volume density times the normal
field component. Tangency on an open band removes the latter term. -/
theorem leaf_flux_of_tangent_band {volumeDensity normal : ℝ → ℝ} {r tangentialFluxDiv : ℝ}
    (tangent : ∀ᶠ s in nhds r, normal s = 0)
    (solenoidal : tangentialFluxDiv + deriv (fun s => volumeDensity s * normal s) r = 0) :
    tangentialFluxDiv = 0 := by
  have eq : (fun s => volumeDensity s * normal s) =ᶠ[nhds r] (fun _ => (0 : ℝ)) :=
    tangent.mono fun s hs => by simp [hs]
  simpa [eq.deriv_eq] using solenoidal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem test_difference (ν : Measure X) (H B G : X → E)
    (ih : Integrable (fun x => ⟪H x, G x⟫) ν) (ib : Integrable (fun x => ⟪B x, G x⟫) ν)
    (flux : (∫ x, ⟪B x, G x⟫ ∂ν) = 0) :
    (∫ x, ⟪H x, G x⟫ ∂ν) = ∫ x, ⟪H x - B x, G x⟫ ∂ν := by
  simp_rw [inner_sub_left]
  rw [integral_sub ih ib, flux, sub_zero]

/-- A nonzero gradient test of the guide gives a uniform field-change
floor. This estimate differentiates neither the equilibrium nor the guide. -/
theorem uniform_test_bound (ν : Measure X) (H B G : X → E) {err : ℝ}
    (ih : Integrable (fun x => ⟪H x, G x⟫) ν) (ib : Integrable (fun x => ⟪B x, G x⟫) ν)
    (ig : Integrable (fun x => ‖G x‖) ν) (flux : (∫ x, ⟪B x, G x⟫ ∂ν) = 0)
    (error : ∀ᵐ x ∂ν, ‖H x - B x‖ ≤ err) :
    |∫ x, ⟪H x, G x⟫ ∂ν| ≤ err * ∫ x, ‖G x‖ ∂ν := by
  rw [test_difference ν H B G ih ib flux, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  have hd : Integrable (fun x => ⟪H x - B x, G x⟫) ν := by
    simpa only [inner_sub_left, Pi.sub_def] using ih.sub ib
  apply integral_mono_ae hd.abs (ig.const_mul err)
  filter_upwards [error] with x hx
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The same fixed test detects a change in surface L². The two explicit
square roots use physical area measure on the leaf. -/
theorem l2_test_bound (ν : Measure X) (H B G : X → E)
    (ih : Integrable (fun x => ⟪H x, G x⟫) ν) (ib : Integrable (fun x => ⟪B x, G x⟫) ν)
    (hd : MemLp (fun x => H x - B x) 2 ν) (hg : MemLp G 2 ν)
    (flux : (∫ x, ⟪B x, G x⟫ ∂ν) = 0) :
    |∫ x, ⟪H x, G x⟫ ∂ν| ≤
      Real.sqrt (∫ x, ‖H x - B x‖ ^ 2 ∂ν) * Real.sqrt (∫ x, ‖G x‖ ^ 2 ∂ν) := by
  rw [test_difference ν H B G ih ib flux]
  apply abs_integral_le_integral_abs.trans
  have hint : Integrable (fun x => ⟪H x - B x, G x⟫) ν := by
    simpa only [inner_sub_left, Pi.sub_def] using ih.sub ib
  apply (integral_mono_ae hint.abs (hd.norm.integrable_mul hg.norm)
    (Filter.Eventually.of_forall fun x => abs_real_inner_le_norm (H x - B x) (G x))).trans
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hp
    (Filter.Eventually.of_forall fun x => norm_nonneg (H x - B x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (G x))
    (by simpa using hd.norm) (by simpa using hg.norm)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using bound

/-- The common N-220 Fourier witness has normalized pairing above
12.5 times the normalized field scale and test gradient below 3.1.
These conservative margins force a gap above four times that scale. -/
theorem marked_mode_gap {scale pairing gradMean err : ℝ}
    (hs : 0 < scale) (he : 0 ≤ err)
    (signal : 12.5 * scale ≤ pairing) (cost : gradMean ≤ 3.1)
    (weakTest : pairing ≤ err * gradMean) : 4 * scale < err := by
  linarith only [hs, signal, weakTest, mul_le_mul_of_nonneg_left cost he]

/-- A warped foliation can share the mismatch between the magnetic field
and its normalized normal spacing. No bound on their derivatives is used. -/
theorem warped_test_bound (ν : Measure X) (H B G : X → E) (spacing : X → ℝ)
    {err oscillation maxField : ℝ}
    (ih : Integrable (fun x => ⟪H x, G x⟫) ν)
    (ib : Integrable (fun x => ⟪spacing x • B x, G x⟫) ν)
    (ig : Integrable (fun x => ‖G x‖) ν)
    (flux : (∫ x, ⟪spacing x • B x, G x⟫ ∂ν) = 0)
    (field : ∀ᵐ x ∂ν, ‖H x - B x‖ ≤ err) (size : ∀ᵐ x ∂ν, ‖B x‖ ≤ maxField)
    (lapse : ∀ᵐ x ∂ν, |1 - spacing x| ≤ oscillation) :
    |∫ x, ⟪H x, G x⟫ ∂ν| ≤ (err + oscillation * maxField) * ∫ x, ‖G x‖ ∂ν := by
  apply uniform_test_bound ν H (fun x => spacing x • B x) G ih ib ig flux
  filter_upwards [field, size, lapse] with x hfield hsize hspacing
  have hs : B x - spacing x • B x = (1 - spacing x) • B x := by
    rw [sub_smul, one_smul]
  calc
    ‖H x - spacing x • B x‖ ≤ ‖H x - B x‖ + ‖B x - spacing x • B x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [hs, norm_smul, Real.norm_eq_abs]
      exact add_le_add hfield
        (mul_le_mul hspacing hsize (norm_nonneg _) ((abs_nonneg _).trans hspacing))

/-- In a general two-angle parametrization, writing surface divergence
in conservative form gives transport of the weighted area density. -/
theorem lapse_transport {area lapse alongArea alongLapse tangentialDiv : ℝ}
    (harea : 0 < area) (hflux : alongLapse * area + lapse * alongArea +
      lapse * area * tangentialDiv = 0) :
    alongLapse = -lapse * (alongArea / area + tangentialDiv) := by
  field_simp [harea.ne']
  linarith only [hflux]

/-- On a physical-flow orbit where the guide's surface divergence is at
most -a, a positive invariant spacing must increase exponentially in time. -/
theorem spacing_growth {u : ℝ → ℝ} {T a : ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 0 < u t)
    (hd : ∀ t ∈ Set.Ioo 0 T, ∃ z, HasDerivAt u z t ∧ a * u t ≤ z) :
    Real.exp (a * T) * u 0 ≤ u T := by
  have hc : ContinuousOn (fun t => Real.log (u t)) (Set.Icc 0 T) :=
    hu.log fun t ht => (hp t ht).ne'
  have hder {t} (ht : t ∈ interior (Set.Icc 0 T)) :
      ∃ z, HasDerivAt (fun s => Real.log (u s)) z t ∧ a ≤ z := by
    have hi : t ∈ Set.Ioo 0 T := by simpa using ht
    have positive := hp t ⟨hi.1.le, hi.2.le⟩
    obtain ⟨z, hz, hz'⟩ := hd t hi
    exact ⟨_, hz.log positive.ne', (le_div_iff₀ positive).2 hz'⟩
  have diff : DifferentiableOn ℝ (fun t => Real.log (u t)) (interior (Set.Icc 0 T)) :=
    fun t ht => (hder ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have floor (t : ℝ) (ht : t ∈ interior (Set.Icc 0 T)) :
      a ≤ deriv (fun s => Real.log (u s)) t := by
    rw [(hder ht).choose_spec.1.deriv]
    exact (hder ht).choose_spec.2
  have h := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hc diff floor
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  rw [sub_zero] at h
  have h' : a * T + Real.log (u 0) ≤ Real.log (u T) := by linarith
  simpa [Real.exp_add, Real.exp_log (hp 0 ⟨le_rfl, hT⟩),
    Real.exp_log (hp T ⟨hT, le_rfl⟩)] using Real.exp_le_exp.mpr h'

end PlasmaLean.Equilibrium.PressureLeafHodge
