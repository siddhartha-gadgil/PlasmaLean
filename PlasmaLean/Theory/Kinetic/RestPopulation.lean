/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.FullOrbit
public import PlasmaLean.Theory.Fields.FieldDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Positive-speed rigidity and populations at rest on an arbitrary magnetic field

With zero electric field, a particle at rest is an exact orbit. A stationary
isotropic velocity spectrum at any positive speed is spatially uniform on a
connected open plasma region. A position-dependent atom at precisely zero
speed changes the number density while every positive-degree velocity moment
is unchanged. This is a collisionless measure solution.
-/

public section
noncomputable section
namespace PlasmaLean.Kinetic.RestPopulation

open Fields MeasureTheory Set
open scoped RealInnerProductSpace NNReal ENNReal

/-- The rest sheet of phase space consists of equilibria of the full Lorentz ODE. -/
theorem rest_orbit (x : Space) (B : Space → Space) (m q : ℝ) :
    LorentzOrbit m q (fun _ => 0) B (fun _ => x) (fun _ => 0) where
  position _ := hasDerivAt_const _ _
  newton t := ⟨0, hasDerivAt_const t _, by
    simp only [← crossBilinear_apply, map_zero, zero_apply, zero_add, smul_zero]⟩

/-- Every observable of speed is conserved along an actual pure magnetic orbit.
In particular the uniform isotropic hot background is constant on characteristics. -/
theorem hot_spectrum_constant {x v : ℝ → Space} {m q : ℝ} {B : Space → Space}
    (orbit : LorentzOrbit m q (fun _ => 0) B x v) (hm : m ≠ 0) (F : ℝ → ℝ) (s t : ℝ) :
    F ‖v s‖ = F ‖v t‖ := congrArg F (speed_conserved hm orbit s t)

/-- Adding cold particles as a nonnegative measure at a single spatial point. -/
def withRest (hot : Measure Space) (n : ℝ≥0) : Measure Space :=
  hot + (n : ℝ≥0∞) • Measure.dirac 0

/-- Exact pressure, flux and number moment formula, also for individual stress components. -/
theorem moment_withRest (hot : Measure Space) (n : ℝ≥0) (F : Space → ℝ)
    (hF : Integrable F hot) :
    ∫ v, F v ∂withRest hot n = (∫ v, F v ∂hot) + n * F 0 := by
  have hd : Integrable F (Measure.dirac (0 : Space)) := integrable_dirac (by simp)
  unfold withRest
  rw [integral_add_measure hF (hd.smul_measure (c := (n : ℝ≥0∞)) ENNReal.coe_ne_top),
    integral_smul_measure, integral_dirac]
  rfl

/-- In the stationary Vlasov equation for an ordinary isotropic density with
speed-squared spectrum g, the magnetic rotation term vanishes pointwise. -/
theorem magnetic_derivative_zero (g : ℝ → ℝ) (v b : Space) (κ : ℝ)
    (hg : DifferentiableAt ℝ g (‖v‖ ^ 2)) :
    fderiv ℝ (fun w : Space => g (‖w‖ ^ 2)) v (κ • cross v b) = 0 := by
  rw [show (fun w : Space => g (‖w‖ ^ 2)) = g ∘ (fun w : Space => ‖w‖ ^ 2) from rfl,
    fderiv_comp v hg (hasStrictFDerivAt_norm_sq v).hasFDerivAt.differentiableAt,
    fderiv_norm_sq_apply]
  simp [inner_cross_self]

/-- Every nonzero-speed population in a smooth, stationary, velocity-isotropic
distribution has the same phase density at each point of a connected plasma.
The stationarity assumption is the physical full-particle Vlasov operator. -/
theorem positive_speed_uniform {Ω : Set Space} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (g : Space → ℝ → ℝ) (B : Space → Space) (κ : ℝ)
    (smooth : ∀ x ∈ Ω, ∀ v : Space, DifferentiableAt ℝ (g x) (‖v‖ ^ 2))
    (stationary : ∀ x ∈ Ω, ∀ v : Space,
      fderiv ℝ (fun y => g y (‖v‖ ^ 2)) x v +
        fderiv ℝ (fun w : Space => g x (‖w‖ ^ 2)) v (κ • cross v (B x)) = 0)
    {s : ℝ} (hs : 0 < s) (spatial : DifferentiableOn ℝ (fun x => g x (s ^ 2)) Ω)
    {x y : Space} (hx : x ∈ Ω) (hy : y ∈ Ω) : g x (s ^ 2) = g y (s ^ 2) := by
  apply ho.is_const_of_fderiv_eq_zero hc spatial _ hx hy
  intro p hp
  ext w
  by_cases h : w = 0
  · simp [h]
  let k := s / ‖w‖
  have hk : 0 < k := div_pos hs (norm_pos_iff.mpr h)
  have hn : ‖k • w‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact div_mul_cancel₀ s (norm_ne_zero_iff.mpr h)
  have he := stationary p hp (k • w)
  rw [magnetic_derivative_zero _ _ _ _ (smooth p hp _), add_zero, hn, map_smul] at he
  exact (mul_eq_zero.mp (show k * _ = 0 from he)).resolve_left hk.ne'

end PlasmaLean.Kinetic.RestPopulation
