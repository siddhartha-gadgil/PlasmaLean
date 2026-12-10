/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicIsobaricSlab
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic

/-!
# A transverse specular population and its induced current gradient

An even material trace on the shaped wall can realize the cold pressure and
heat measurements with a hole at grazing. The opposite-charge characteristic
extension is neutral. Its tangential current has a strictly signed normal
derivative in a tangent magnetic field.
-/

public section
noncomputable section

namespace PlasmaLean.Design.TransverseWallPopulation

open MeasureTheory Set Matrix

/-- Equal numbers in two momentum components let one scalar weight match a
strictly intermediate target pressure exactly while preserving occupations. -/
theorem positive_retuning {low high : ℝ} (h₁ : low < 480652.9902) (h₂ : 480652.9902 < high) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ (1 - w) * low + w * high = 480652.9902 :=
  ⟨_, GyrotropicIsobaricSlab.mixture h₁ h₂⟩

/-- For the common momentum law use pressure per full reference number,
before the two fuel half-weights. A one-pascal departure from the balanced
per-population value leaves each readout strictly below the edge ceiling. -/
theorem wall_temperature {P : ℝ} (near : |P - 480652.9902 / 2| ≤ 1) :
    0.099 < P / (1.505e22 * 1.602176634e-16) ∧ P / (1.505e22 * 1.602176634e-16) < 0.1 := by
  obtain ⟨lo, hi⟩ := abs_le.mp near
  constructor
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.505e22 * 1.602176634e-16)).mpr
    linarith
  · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1.505e22 * 1.602176634e-16)).mpr
    linarith

/-- Rates of spatial and momentum change acquire a common reciprocal
relativistic mass. Under simultaneous momentum and charge reversal the
stationary transport equation acquires the opposite sign. -/
theorem paired_transport {stream magnetic q d₁ d₂ : ℝ} (mass : 0 < d₁)
    (positive : (stream + q * magnetic) / d₁ = 0) :
    (-stream + (-q) * magnetic) / d₂ = 0 := by
  have h := (div_eq_zero_iff.mp positive).resolve_right mass.ne'
  rw [show -stream + -q * magnetic = 0 by linarith only [h], zero_div]

/-- In Cartesian phase space the differential of momentum reversal conjugates
the actual two transport generators up to sign. The magnetic turn p × H is
odd in p. This proves stationarity for the reversed pullback. -/
theorem reversed_stationary {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P × P → ℝ) (turn : P → P) (q : ℝ) (x p : P)
    (smooth : DifferentiableAt ℝ F (x, -p)) (odd : turn (-p) = -turn p)
    (positive : fderiv ℝ F (x, -p) (-p, q • turn (-p)) = 0) :
    fderiv ℝ (fun z : P × P => F (z.1, -z.2)) (x, p) (p, (-q) • turn p) = 0 := by
  let R := (ContinuousLinearMap.fst ℝ P P).prod (-(ContinuousLinearMap.snd ℝ P P))
  change fderiv ℝ (F ∘ R) (x, p) (p, (-q) • turn p) = 0
  rw [fderiv_comp (x, p) smooth R.differentiableAt, R.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (x, -p) (p, -((-q) • turn p)) = 0
  have h := congrArg Neg.neg positive
  simpa [odd, ← map_neg] using h

/-- A strictly transverse characteristic attains every indicated collar
depth exactly once on its controlled time interval. -/
theorem unique_depth {distance : ℝ → ℝ} {T speed s : ℝ}
    (time : 0 < T) (positive : 0 < speed) (start : distance 0 = 0)
    (cont : ContinuousOn distance (Icc 0 T))
    (smooth : DifferentiableOn ℝ distance (interior (Icc 0 T)))
    (lower : ∀ t ∈ interior (Icc 0 T), speed ≤ deriv distance t)
    (depth : 0 ≤ s ∧ s ≤ speed * T) : ∃! t, t ∈ Icc 0 T ∧ distance t = s := by
  have increase := strictMonoOn_of_deriv_pos (convex_Icc 0 T) cont
    (fun t ht => positive.trans_le (lower t ht))
  have far := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv cont smooth lower
    0 ⟨le_rfl, time.le⟩ T ⟨time.le, le_rfl⟩ time.le
  rw [start, sub_zero, sub_zero] at far
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc time.le cont
    (show s ∈ Icc (distance 0) (distance T) from ⟨by simpa only [start] using depth.1,
      depth.2.trans far⟩)
  exact ⟨t, ⟨ht, eq⟩, fun y hy => increase.injOn hy.1 ht (hy.2.trans eq.symm)⟩

/-- Momentum reversal preserves the density integral in each spatial fibre.
Half D and half T share the full positive-charge law. -/
theorem exact_neutrality (F : (Fin 3 → ℝ) → ℝ) :
    (∫ p, (1 / 2 : ℝ) * F p) + (∫ p, (1 / 2 : ℝ) * F p) - (∫ p, F (-p)) = 0 := by
  rw [integral_neg_eq_self, integral_const_mul]
  ring

/-- With transverse coordinates u = p·n, w = p·(b×n), the Lorentz
derivative of w/u has a sign independent of the tangential distribution. -/
theorem slope_of_pitch {u w H : ℝ} (away : u ≠ 0) :
    ((-H * u) * u - w * (H * w)) / u ^ 2 = -H * (1 + (w / u) ^ 2) := by
  field_simp
  ring

/-- If F/D = u²h, the apparent grazing pole in the integration by parts
cancels. The two exact derivatives here are those of uw²h and −u²wh. -/
theorem regularized_pitch {u w h hu hw : ℝ} :
    w * (2 * w * h + u * (w * hu - u * hw)) - (u ^ 2 + w ^ 2) * h =
    (w ^ 2 * h + u * w ^ 2 * hu) + (-(u ^ 2) * h - u ^ 2 * w * hw) := by ring

/-- Transverse momentum coordinates in the oriented orthonormal wall frame. -/
abbrev Plane := Fin 2 → ℝ

/-- Coordinate fluxes in the regularized momentum integration by parts. -/
def pitchFlux (h : Plane → ℝ) : Fin 2 → Plane → ℝ :=
  ![fun x => x 0 * (x 1) ^ 2 * h x, fun x => -(x 0) ^ 2 * x 1 * h x]

/-- The divergence of the regularized momentum flux, with actual Fréchet
derivatives in both transverse momentum directions. -/
theorem pitchFlux_divergence (h : Plane → ℝ) (p : Plane) (smooth : DifferentiableAt ℝ h p) :
    (∑ i : Fin 2, fderiv ℝ (pitchFlux h i) p (Pi.single i 1)) =
    p 1 * (2 * p 1 * h p + p 0 * (p 1 * fderiv ℝ h p (Pi.single 0 1) -
      p 0 * fderiv ℝ h p (Pi.single 1 1))) - ((p 0) ^ 2 + (p 1) ^ 2) * h p := by
  have n := hasFDerivAt_apply (𝕜 := ℝ) 0 p
  have t := hasFDerivAt_apply (𝕜 := ℝ) 1 p
  have dn := (n.mul (t.mul t)).mul smooth.hasFDerivAt
  have dt := (((n.mul n).neg).mul t).mul smooth.hasFDerivAt
  change HasFDerivAt (fun x : Plane => x 0 * (x 1 * x 1) * h x) _ p at dn
  change HasFDerivAt (fun x : Plane => -(x 0 * x 0) * x 1 * h x) _ p at dt
  rw [Fin.sum_univ_two]
  simp only [pitchFlux, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
  rw [dn.fderiv, dt.fderiv]
  simp [ContinuousLinearMap.proj_apply]
  ring

/-- Integration over an enclosing transverse momentum box kills the exact
divergence. Applying this for every parallel momentum proves the wall-jet
integration by parts, including spectra with only a quadratic grazing zero. -/
theorem integrated_pitchFlux (a b : Plane) (box : a ≤ b) (h : Plane → ℝ)
    (smooth : Differentiable ℝ h)
    (boundary : ∀ p i, p i = a i ∨ p i = b i → h p = 0)
    (finite : IntegrableOn (fun x => ∑ i : Fin 2, fderiv ℝ (pitchFlux h i) x
      (Pi.single i 1)) (Icc a b)) :
    (∫ p in Icc a b, p 1 * (2 * p 1 * h p + p 0 * (p 1 * fderiv ℝ h p (Pi.single 0 1) -
      p 0 * fderiv ℝ h p (Pi.single 1 1))) - ((p 0) ^ 2 + (p 1) ^ 2) * h p) = 0 := by
  have df (i : Fin 2) : Differentiable ℝ (pitchFlux h i) := by
    fin_cases i
    · change Differentiable ℝ (fun x : Plane => x 0 * (x 1) ^ 2 * h x)
      fun_prop
    · change Differentiable ℝ (fun x : Plane => -(x 0) ^ 2 * x 1 * h x)
      fun_prop
  have div := integral_divergence_of_hasFDerivAt_off_countable' a b box (pitchFlux h)
    (fun i => fderiv ℝ (pitchFlux h i)) ∅ Set.countable_empty
    (fun i => (df i).continuous.continuousOn) (fun x _ i => (df i x).hasFDerivAt) finite
  have face (i : Fin 2) (p : Plane) (edge : p i = a i ∨ p i = b i) : pitchFlux h i p = 0 := by
    have hz := boundary p i edge
    fin_cases i <;> simp [pitchFlux, hz]
  have hi (i : Fin 2) (y : Fin 1 → ℝ) := face i (i.insertNth (b i) y) (Or.inr (by simp))
  have lo (i : Fin 2) (y : Fin 1 → ℝ) := face i (i.insertNth (a i) y) (Or.inl (by simp))
  simp only [hi, lo, integral_zero, sub_zero, Finset.sum_const_zero] at div
  simpa only [pitchFlux_divergence h _ (smooth _)] using div

/-- The current-gradient magnitude from the surviving cold electrons alone;
the ion and squared transverse-pitch contributions have the same sign. -/
theorem current_gradient_floor {guide magnitude weight : ℝ} (field : 0 < guide)
    (cold : 0.999 * 1.505e22 / (1.001 * 9.110e-31) ≤ weight)
    (slope : guide * ((1.602e-19) ^ 2 * weight) ≤ magnitude) :
    4.2e14 * guide < magnitude := by
  have h := mul_le_mul_of_nonneg_left cold
    (show 0 ≤ guide * (1.602e-19 : ℝ) ^ 2 by positivity)
  nlinarith only [field, slope, h]

/-- A stationary harmonic guide has zero curl derivative, which excludes
the measured nonzero current jet under static Ampère. -/
theorem no_harmonic_ampere {μ magnitude guide : ℝ} (vacuum : 0 < μ) (field : 0 < guide)
    (measured : 4.2e14 * guide < magnitude) (ampere : μ * magnitude = 0) : False := by
  have positive : 0 < magnitude := by linarith only [field, measured]
  exact (mul_pos vacuum positive).ne' ampere

end PlasmaLean.Design.TransverseWallPopulation
