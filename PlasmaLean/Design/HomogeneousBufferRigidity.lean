/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.KineticMomentumSymmetry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Angular rigidity of one laboratory-homogeneous buffer on a vacuum guide

The pointwise vacuum Jacobian, the entropy production of a matched scattering
operator, and the angular residual give independent restrictions. The continuum
kinetic reductions and the spherical harmonic identities are in N-413.
-/

public section
noncomputable section
namespace PlasmaLean.Design.HomogeneousBufferRigidity
open MeasureTheory
open scoped BigOperators

/-- A symmetric trace-free Jacobian of the form u ⊗ h with u nonzero must vanish.
These two identities are precisely curl-free and solenoidal for a field whose
image locally lies in an affine line. -/
theorem affine_gradient_zero {ι : Type*} [Fintype ι] (u h : ι → ℝ)
    (axis : 0 < ∑ i, (u i) ^ 2)
    (curl : ∀ i j, u i * h j = u j * h i) (divergence : ∑ i, u i * h i = 0) :
    h = 0 := by
  funext j
  have contraction : (∑ i, (u i) ^ 2) * h j = (∑ i, u i * h i) * u j := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (u i) ^ 2 * h j = u i * (u i * h j) := by ring
      _ = u i * (u j * h i) := by rw [curl i j]
      _ = u i * h i * u j := by ring
  rw [divergence, zero_mul] at contraction
  exact (mul_eq_zero.mp contraction).resolve_left axis.ne'

/-- The symmetrized relative-entropy integrand is strictly positive away from
the matched target. Positive densities suffice, with no smallness condition. -/
theorem strict_entropy {f target : ℝ} (hf : 0 < f) (ht : 0 < target) (different : f ≠ target) :
    0 < (f - target) * (Real.log f - Real.log target) := by
  rcases lt_or_gt_of_ne different with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log hf h))
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log ht h))

/-- A nonconstant spatial rate has zero entropy production in a common laboratory
distribution, after testing the rotation difference and using moment matching.
This forces equality on the entire disjoint union of occupied species. -/
theorem matched_gain_rigid {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f target : X → ℝ} (positive : ∀ᵐ x ∂μ, 0 < f x ∧ 0 < target x)
    (finite : Integrable (fun x => (f x - target x) * (Real.log (f x) - Real.log (target x))) μ)
    (balance : (∫ x, (f x - target x) * (Real.log (f x) - Real.log (target x)) ∂μ) = 0) :
    f =ᵐ[μ] target := by
  have nn : 0 ≤ᵐ[μ] fun x => (f x - target x) * (Real.log (f x) - Real.log (target x)) := by
    filter_upwards [positive] with x hx
    by_cases same : f x = target x
    · simp [same]
    · exact (strict_entropy hx.1 hx.2 same).le
  have zero := (integral_eq_zero_iff_of_nonneg_ae nn finite).mp balance
  filter_upwards [zero, positive] with x hx hp
  by_contra ne
  exact (strict_entropy hp.1 hp.2 ne).ne' hx

/-- Two vanishing rotation generators imply vanishing of their commutator. -/
theorem commutator_annihilates {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B C : E →ₗ[ℝ] E) (f : E) (first : A f = 0) (second : B f = 0)
    (bracket : C f = A (B f) - B (A f)) : C f = 0 := by simp [bracket, first, second]

/-- The difference in the loss rate is real and the rotation generator is skew.
Their squared residuals add exactly, including for signed rate differences. -/
theorem skew_rate_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (rotation mode : E) (frequency rate : ℝ) (skew : inner ℝ rotation mode = 0) :
    ‖frequency • rotation + rate • mode‖ ^ 2 =
      frequency ^ 2 * ‖rotation‖ ^ 2 + rate ^ 2 * ‖mode‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right, skew, mul_pow]

/-- On degree l the full angular energy is l(l+1) times mass, and the normal
axis carries at most l² times mass. The other two axes see at least l times mass. -/
theorem two_axis_energy {l mass one two last : ℝ}
    (spherical : one + two + last = l * (l + 1) * mass) (order : last ≤ l ^ 2 * mass) :
    l * mass ≤ one + two := by nlinarith only [spherical, order]

/-- In the plane of two laboratory guide differences, the smaller eigenvalue
of their Gram matrix is at least determinant divided by trace. -/
theorem gram_floor {small large trace det : ℝ} (tr : trace = small + large)
    (positive : 0 < trace) (area : det = small * large) : det / trace ≤ small := by
  apply (div_le_iff₀ positive).2
  nlinarith only [area, tr, sq_nonneg small, congrArg (small * ·) tr]

/-- The degree-by-degree necessary residual bound for two differences of the
kinetic equation. The angular energy coefficients and damping terms are measured
before integration over the momentum radius. -/
theorem spectral_residual {r₁ r₂ t₁ t₂ frequency c₁ c₂ l mass gram : ℝ}
    (first : r₁ = frequency ^ 2 * t₁ + c₁ ^ 2 * mass)
    (second : r₂ = frequency ^ 2 * t₂ + c₂ ^ 2 * mass)
    (angular : gram * l * mass ≤ t₁ + t₂) :
    (frequency ^ 2 * gram * l + c₁ ^ 2 + c₂ ^ 2) * mass ≤ r₁ + r₂ := by
  have h := mul_le_mul_of_nonneg_left angular (sq_nonneg frequency)
  linarith only [first, second, h]

/-- For even frame-following spectra the odd spatial streaming term must
vanish, because both the matched source and time derivative are even. -/
theorem even_streaming {time source spatial : ℝ}
    (forward : time + spatial = source) (reverse : time - spatial = source) : spatial = 0 := by
  linarith

/-- Opposite pairs of azimuths remove the first angular harmonics. Their
axis and diagonal sums isolate the two transverse shear components. -/
theorem transverse_shear {constant slope diagonal offDiagonal : ℝ} (pitch : slope ≠ 0)
    (axis₁ : constant + slope * diagonal = 0) (axis₂ : constant - slope * diagonal = 0)
    (diagonalPair : constant + slope * offDiagonal = 0) :
    diagonal = 0 ∧ offDiagonal = 0 := by
  have c : constant = 0 := by linarith
  rw [c, zero_add] at axis₁ diagonalPair
  exact ⟨(mul_eq_zero.mp axis₁).resolve_left pitch,
    (mul_eq_zero.mp diagonalPair).resolve_left pitch⟩

/-- Tangent-field normalization can be cleared in the shear certificate.
On normal and transverse-tangent unit directions the analytic tensor
has the indicated multiple of the off-diagonal vacuum Jacobian. -/
theorem wall_shear_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D J : E →ₗ[ℝ] E) (n tangent : E) (s trace : ℝ)
    (selfAdj : ∀ z : E, inner ℝ n (D z) = inner ℝ (D n) z)
    (normal : D n = s • n) (transverse : D tangent = s • tangent)
    (orthogonal : inner ℝ n tangent = 0) :
    2 * inner ℝ n (D (J (D tangent))) - trace * inner ℝ n (D tangent) =
      2 * s ^ 2 * inner ℝ n (J tangent) := by
  rw [selfAdj, normal, transverse, map_smul]
  simp [inner_smul_left, inner_smul_right, orthogonal]
  ring

/-- An isotropic distribution with isotropic sources, or a radial density
subject to the separate odd streaming equation, has zero spatial gradient. -/
theorem radial_gradient_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (grad : E) (stream : ∀ p : E, inner ℝ p grad = 0) : grad = 0 := by
  simpa using stream grad

/-- A finite integrated scalar scattering rate cannot erase a nonzero
fuel-free initial distortion while preserving the fixed matched moments. -/
theorem finite_exposure_retains {f initial target exposure : ℝ} (nonthermal : initial ≠ target)
    (law : f - target = Real.exp (-exposure) * (initial - target)) : f ≠ target := by
  intro equilibrium
  have nz := mul_ne_zero (Real.exp_pos (-exposure)).ne' (sub_ne_zero.mpr nonthermal)
  apply nz
  rw [← law, equilibrium, sub_self]

end PlasmaLean.Design.HomogeneousBufferRigidity
