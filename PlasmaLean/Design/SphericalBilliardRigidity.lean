/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.KineticWallImpulse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-! # Inverse angular data and penetration in a spherical billiard

The Abel kernel composition recovers the cumulative incidence profile.
Spherical chord geometry also controls pressure deposited in an interior
ball, including the endpoint inventory in a finite observation.
-/

public section
noncomputable section
namespace PlasmaLean.Design.SphericalBilliardRigidity
open MeasureTheory Set Real

/-- Mass of the composed Abel kernel in the affine chord coordinate. -/
theorem arcsine_kernel :
    (∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹) = Real.pi := by
  have h := Polynomial.Chebyshev.integral_measureT_eq_integral_cos (f := fun _ : ℝ => (1 : ℝ))
  rw [Polynomial.Chebyshev.integral_measureT] at h
  simpa using h

/-- The two endpoint singularities integrate to π on every nondegenerate
chord. This is the inner integral in Abel inversion. -/
theorem abel_kernel {x y : ℝ} (hxy : x < y) :
    (∫ z in x..y, (Real.sqrt ((z - x) * (y - z)))⁻¹) = Real.pi := by
  let h := (y - x) / 2
  let c := (x + y) / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have left : h * (-1) + c = x := by dsimp [h, c]; ring
  have right : h * 1 + c = y := by dsimp [h, c]; ring
  let f := fun z : ℝ => (Real.sqrt ((z - x) * (y - z)))⁻¹
  have affine := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) f h c
  rw [left, right] at affine
  change (∫ z in x..y, f z) = Real.pi
  rw [← affine, smul_eq_mul, ← intervalIntegral.integral_const_mul, ← arcsine_kernel]
  apply intervalIntegral.integral_congr
  intro u _
  have factor : (h * u + c - x) * (y - (h * u + c)) = h ^ 2 * (1 - u ^ 2) := by
    dsimp [h, c]; ring
  dsimp only [f]
  rw [factor, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le, mul_inv_rev]
  field_simp [hh.ne']

/-- Integrating the triangular Abel kernel after interchanging the
order recovers a cumulative profile, including for measurable data with
no grazing plateau. The lower endpoint has zero measure. -/
theorem abel_after_exchange (a : ℝ → ℝ) (x b : ℝ) :
    (∫ y in Ioc x b, ∫ z in x..y, a y * (Real.sqrt ((z - x) * (y - z)))⁻¹) =
      Real.pi * ∫ y in Ioc x b, a y := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  change (∫ z in x..y, a y * (Real.sqrt ((z - x) * (y - z)))⁻¹) = Real.pi * a y
  rw [intervalIntegral.integral_const_mul, abel_kernel hy.1, mul_comm]

/-- The positive kernel in the second Abel integral transfers an
interior pressure error to an incident-tail error with its exact mass. -/
theorem cumulative_stability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f w : X → ℝ) {ε : ℝ} (hw : Integrable w μ) (hf : Integrable f μ)
    (bound : ∀ᵐ x ∂μ, |f x| ≤ ε * w x) :
    |∫ x, f x ∂μ| ≤ ε * ∫ x, w x ∂μ := by
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hf.abs (hw.const_mul _) bound)

/-- After the two Abel integrations, equality of the continuous profiles'
cumulative functions determines the profile on the open interval. -/
theorem recover_continuous {a : ℝ → ℝ} (ha : Continuous a) {p x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (cumulative : ∀ z ∈ Ioo (0 : ℝ) 1, (∫ t in (0 : ℝ)..z, a t) = p * z) :
    a x = p := by
  have da := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
    (ha.intervalIntegrable _ _) ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have eq : (fun z : ℝ => ∫ t in (0 : ℝ)..z, a t) =ᶠ[nhds x] fun z => p * z :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) cumulative
  have db : HasDerivAt (fun z : ℝ => p * z) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  exact (da.congr_of_eventuallyEq eq.symm).unique db

/-- Nontrivial even Funk multipliers force the corresponding coefficients
of the orientation profile to vanish. -/
theorem even_mode {eigen coeff : ℝ} (nonzero : eigen ≠ 0) (h : eigen * coeff = 0) :
    coeff = 0 := (mul_eq_zero.mp h).resolve_left nonzero

/-- Radius-squared and radial cosine determine the incidence cosine
at the material hit by the same straight chord. -/
theorem incidence_identity (s u : ℝ) :
    1 - s ^ 2 * (1 - u ^ 2) = 1 - s ^ 2 + s ^ 2 * u ^ 2 := by ring

/-- The portion of a chord inside the σ-core is at most σ times its
length in the entire ball. The omitted radical is zero on missing rays. -/
theorem core_chord {σ t : ℝ} (hs : 0 ≤ σ) (hs1 : σ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (t ^ 2 + σ ^ 2 - 1) ≤ σ * t := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hs ht, ?_⟩
  have h := mul_nonneg (show 0 ≤ 1 - σ ^ 2 by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs1)])
    (show 0 ≤ 1 - t ^ 2 by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)])
  nlinarith

/-- A bounded penetration factor converts the distribution of wall
normal impulses into an upper bound on stationary core occupancy. -/
theorem stationary_penetration {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t : X → ℝ) {σ : ℝ} (hs : 0 ≤ σ) (hs1 : σ ≤ 1)
    (ht : ∀ x, t x ∈ Icc (0 : ℝ) 1)
    (hi : Integrable (fun x => t x * Real.sqrt ((t x) ^ 2 + σ ^ 2 - 1)) μ)
    (h₂ : Integrable (fun x => (t x) ^ 2) μ) :
    (∫ x, t x * Real.sqrt ((t x) ^ 2 + σ ^ 2 - 1) ∂μ) ≤ σ * ∫ x, (t x) ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hi (h₂.const_mul _)
  intro x
  have h := mul_le_mul_of_nonneg_left (core_chord hs hs1 (ht x).1 (ht x).2) (ht x).1
  linarith

/-- A finite observation with N impacts can have at most one additional
chord's worth of core residence. The budget multiplies by particle speed. -/
theorem finite_residence {N : ℕ} {V R σ t time : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ σ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs1 : σ ≤ 1)
    (res : V * time ≤ ((N : ℝ) + 1) * (2 * R * Real.sqrt (t ^ 2 + σ ^ 2 - 1))) :
    V * time ≤ 2 * R * σ * ((N : ℝ) * t + 1) := by
  have a := core_chord hs hs1 ht ht1
  have h := mul_le_mul_of_nonneg_left a (show 0 ≤ ((N : ℝ) + 1) * (2 * R) by positivity)
  have b := mul_le_mul_of_nonneg_left ht1 (mul_nonneg (show 0 ≤ 2 * R by positivity) hs)
  linarith

/-- The N345 mean power and inertia trials at the chosen spherical wall
leave at most 142 Pa of mean normal stress. -/
theorem wall_normal_142 {p normal Q M : ℝ} (wall : p ≤ 480653) (power : Q ≤ 600)
    (mass : M ≤ 0.197 + 6.07e-7 * p)
    (trial : 54 * normal - 5832 * M ≤ 8 * Q) : normal < 142 := by linarith

/-- At a 0.60-radius core the stationary weighted ball inequality places
the mean pressure below 395 Pa; a 1.5 s operating gate requires R>413 m
under the stated initial momentum inventory. -/
theorem operating_scales {core normal R : ℝ} (cap : normal < 142) :
    (0.60 ^ 2 * core ≤ normal → core < 395) ∧
    (429000 ≤ core → 0.60 ^ 2 * core ≤ normal + 2 * R * 840 / (3 * 1.5) → 413 < R) := by
  constructor
  · intro h
    linarith
  · intro h g
    norm_num at g
    linarith

/-- A constant high-pressure collar with nonnegative interior pressure
must have very small relative depth under the normal-stress budget. -/
theorem collar_depth {d : ℝ} (hd1 : d ≤ 1)
    (cap : 1 - (1 - d) ^ 3 < 0.000323) : d < 0.00010768 := by
  by_contra! h
  have lower : 0 ≤ 1 - d := by linarith
  have cmp := pow_le_pow_left₀ lower (show 1 - d ≤ 1 - 0.00010768 by linarith) 3
  linarith

end PlasmaLean.Design.SphericalBilliardRigidity
