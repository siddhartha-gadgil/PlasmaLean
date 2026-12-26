/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.VacuumPressure
public import PlasmaLean.Theory.Kinetic.FullOrbit
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A pressure layer must meet a protected inner field tangentially

Scalar force balance gives dp(B) = 0. If dp = a du and a ≠ 0 arbitrarily
close to the lip from inside the transition, divide there before taking the
limit. The limiting inner field must annihilate the limiting coordinate
differential. The slope may vanish to all orders at the lip itself.
-/
public section
noncomputable section
namespace PlasmaLean.VacuumPressure

open Fields Kinetic Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

variable {μ : ℝ} {B : Space → Space} {p u : Space → ℝ} {Ω : Set Space} {x z : Space}

/-- An actual scalar pressure in Maxwell force balance is a field-line first integral. -/
theorem BalanceOn.pressure_derivative_field (h : BalanceOn μ B p Ω) (hx : x ∈ Ω) :
    fderiv ℝ p x (B x) = 0 := by
  rw [← inner_gradient_left, (h.hasGradientAt x hx).gradient, real_inner_comm]
  exact inner_cross_self' _ _

/-- Divide by a nonzero pressure slope at a point in the varying layer. -/
theorem BalanceOn.tangent_of_active_pressure (h : BalanceOn μ B p Ω) (hx : x ∈ Ω)
    {a : ℝ} {L : Space →L[ℝ] ℝ} (ha : a ≠ 0) (hgrad : fderiv ℝ p x = a • L) :
    L (B x) = 0 := by
  have hw := h.pressure_derivative_field hx
  rw [hgrad, smul_apply, smul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left ha

/-- At frequently active sample points, annihilation survives any limit of
the magnetic vectors and coordinate covectors. No slope limit is required. -/
theorem BalanceOn.lip_tangent_of_frequently_active (h : BalanceOn μ B p Ω)
    {ι : Type*} {l : Filter ι} {X : ι → Space} {a : ι → ℝ} {L : ι → Space →L[ℝ] ℝ}
    {h₀ : Space} {L₀ : Space →L[ℝ] ℝ}
    (hB : Tendsto (fun i => B (X i)) l (𝓝 h₀)) (hL : Tendsto L l (𝓝 L₀))
    (hactive : ∃ᶠ i in l, X i ∈ Ω ∧ a i ≠ 0 ∧ fderiv ℝ p (X i) = a i • L i) :
    L₀ h₀ = 0 := by
  have hcont : Continuous (fun w : (Space →L[ℝ] ℝ) × Space => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpair : Tendsto (fun i => L i (B (X i))) l (𝓝 (L₀ h₀)) :=
    (hcont.tendsto _).comp (hL.prodMk_nhds hB)
  have hz : ∃ᶠ i in l, L i (B (X i)) = 0 :=
    hactive.mono fun _ hi => h.tangent_of_active_pressure hi.1 hi.2.1 hi.2.2
  exact by_contra fun hn => hz (hpair.eventually_ne hn)

/-- An exact equilibrium approaching a prescribed transverse guide pays a
minimum field perturbation at the lip. This bound is independent of the
size of the nonzero pressure slopes inside the layer. -/
theorem BalanceOn.lip_field_change_lower_bound (h : BalanceOn μ B p Ω)
    {ι : Type*} {l : Filter ι} {X : ι → Space} {a : ι → ℝ} {L : ι → Space →L[ℝ] ℝ}
    {B₀ : Space} {L₀ : Space →L[ℝ] ℝ} (H₀ : Space)
    (hB : Tendsto (fun i => B (X i)) l (𝓝 B₀)) (hL : Tendsto L l (𝓝 L₀))
    (hactive : ∃ᶠ i in l, X i ∈ Ω ∧ a i ≠ 0 ∧ fderiv ℝ p (X i) = a i • L i) :
    |L₀ H₀| ≤ ‖L₀‖ * ‖H₀ - B₀‖ := by
  have hz := h.lip_tangent_of_frequently_active hB hL hactive
  simpa only [map_sub, hz, sub_zero, Real.norm_eq_abs] using L₀.le_opNorm (H₀ - B₀)

/-- Sequence criterion for rejection. The limiting protected field may be
given directly, even when the lip lies outside the open layer domain. -/
theorem not_balanceOn_of_transverse_lip {X : ℕ → Space} {a : ℕ → ℝ} {H₀ : Space}
    (hx : Tendsto X atTop (𝓝 z)) (hB : Tendsto (fun n => B (X n)) atTop (𝓝 H₀))
    (hu : ContinuousAt (fderiv ℝ u) z)
    (hactive : ∃ᶠ n in atTop, X n ∈ Ω ∧ a n ≠ 0 ∧ fderiv ℝ p (X n) = a n • fderiv ℝ u (X n))
    (htrans : fderiv ℝ u z H₀ ≠ 0) : ¬ BalanceOn μ B p Ω := by
  intro h
  exact htrans (h.lip_tangent_of_frequently_active hB (hu.tendsto.comp hx) hactive)

/-- The physical inner-lip test for an actual profile p = P ∘ u on the
changing side. Equality is only required locally at the active samples.
A continuous field matching H₀ at the lip fixes the one-sided trace. -/
theorem not_balanceOn_of_transverse_profile_lip {X : ℕ → Space} {P : ℝ → ℝ} {H₀ : Space}
    (hx : Tendsto X atTop (𝓝 z)) (hB : ContinuousAt B z) (hprotected : B z = H₀)
    (hu : ContDiffAt ℝ 1 u z)
    (hactive : ∃ᶠ n in atTop, X n ∈ Ω ∧ DifferentiableAt ℝ u (X n) ∧
      DifferentiableAt ℝ P (u (X n)) ∧ deriv P (u (X n)) ≠ 0 ∧
      p =ᶠ[𝓝 (X n)] P ∘ u)
    (htrans : fderiv ℝ u z H₀ ≠ 0) : ¬ BalanceOn μ B p Ω := by
  apply not_balanceOn_of_transverse_lip (a := fun n => deriv P (u (X n))) hx
    (hprotected ▸ hB.tendsto.comp hx)
    ((hu.fderiv_right (m := 0) (by norm_num)).continuousAt) _ htrans
  apply hactive.mono
  rintro n ⟨hn, hud, hPd, hPn, heq⟩
  refine ⟨hn, hPn, ?_⟩
  exact (heq.fderiv_eq (𝕜 := ℝ)).trans
    (hPd.hasDerivAt.comp_hasFDerivAt _ hud.hasFDerivAt).fderiv

/-- Lower bound for the local force error when a proposed field crosses a
pressure level. The absolute error bound carries the actual slope factor. -/
theorem pressure_layer_force_error (a : ℝ) (N J V : Space) :
    |a| * |⟪N, V⟫| ≤ ‖a • N - cross J V‖ * ‖V‖ := by
  have hz : ⟪cross J V, V⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_self' _ _
  simpa only [inner_sub_left, real_inner_smul_left, hz, sub_zero, abs_mul] using
    abs_real_inner_le_norm (a • N - cross J V) V

/-- A nonzero weighted moment of the normal component supplies a transverse
point on the proposed inner surface. The weight can be a Fourier test. -/
theorem exists_transverse_of_mode {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {wall H : A → Space} {w : A → ℝ}
    (hm : (∫ t, w t * fderiv ℝ u (wall t) (H t) ∂ν) ≠ 0) :
    ∃ t, fderiv ℝ u (wall t) (H t) ≠ 0 := by
  by_contra! hz
  exact hm (by simp [hz])

/-- An analytic radial mode with a nonzero derivative somewhere has nonzero
derivative at all sufficiently close radii distinct from any specified radius. -/
theorem radial_mode_derivative_punctured {A : ℝ → ℝ} {I : Set ℝ} {r₀ : ℝ}
    (hA : AnalyticOnNhd ℝ A I) (hc : IsPreconnected I) (hr : r₀ ∈ I)
    (hvar : ∃ r ∈ I, deriv A r ≠ 0) : ∀ᶠ r in 𝓝[≠] r₀, deriv A r ≠ 0 := by
  by_contra! hz
  obtain ⟨r, hri, hn⟩ := hvar
  exact hn (hA.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hr hz hri)

/-- Different mode values at two radii give the derivative witness by the
mean-value theorem. In particular, a finite difference need not fix the value
of the derivative at the exact chosen lip. -/
theorem radial_mode_of_two_radii {A : ℝ → ℝ} {I : Set ℝ} {r₀ a b : ℝ}
    (hA : AnalyticOnNhd ℝ A I) (hc : IsPreconnected I) (hr : r₀ ∈ I)
    (hab : a < b) (hI : Icc a b ⊆ I) (hd : A b ≠ A a) :
    ∀ᶠ r in 𝓝[≠] r₀, deriv A r ≠ 0 := by
  apply radial_mode_derivative_punctured hA hc hr
  obtain ⟨c, hc', heq⟩ := exists_deriv_eq_slope A hab
    (fun x hx => (hA x (hI hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hA x (hI (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt)
  exact ⟨c, hI (Ioo_subset_Icc_self hc'), heq ▸ div_ne_zero (sub_ne_zero.mpr hd)
    (sub_ne_zero.mpr hab.ne')⟩

/-- A quadratic radial mode has different values at two radii on opposite
sides of a lip, while its derivative vanishes at the lip itself. -/
theorem two_radii_stationary_lip_example (r₀ : ℝ) :
    let A := fun r : ℝ => (r - r₀) ^ 2
    A (r₀ - 1) ≠ A (r₀ + 2) ∧ deriv A r₀ = 0 := by
  dsimp only
  constructor
  · ring_nf
    norm_num
  · simp

end PlasmaLean.VacuumPressure
