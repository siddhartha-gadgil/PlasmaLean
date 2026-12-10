/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.HarmonicPulseWallExclusion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Convex angular pressure on the shaped material

Circular integration by parts converts the angular response into a weighted
Hessian. A positive definite shape operator then detects every nonzero
positive semidefinite Hessian. A finite Fourier packet gives an area bound
for the strongly elliptic part of the actual weakly shaped wall.
-/

public section
noncomputable section

namespace PlasmaLean.Design.ConvexAngularPressure

open MeasureTheory Set

/-- On a circle rotating the unit momentum between its normal coordinate
and one tangential coordinate, the integrated response to a tangential
derivative has a nonnegative Hessian weight. The other tangent coordinate
is held fixed. Averaging these identities gives the full sphere identity. -/
theorem circular_angular_ibp (a : ℝ) (g dg : ℝ → ℝ)
    (derivative : ∀ x, HasDerivAt g (dg x) x) (regular : Continuous dg) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), a * Real.sin t * g (a * Real.sin t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (a * Real.cos t) ^ 2 * dg (a * Real.sin t) := by
  let h := fun t : ℝ => a * Real.cos t * g (a * Real.sin t)
  let left := fun t : ℝ => a * Real.sin t * g (a * Real.sin t)
  let right := fun t : ℝ => (a * Real.cos t) ^ 2 * dg (a * Real.sin t)
  have gc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (derivative x).continuousAt)
  have lc : Continuous left := by dsimp [left]; fun_prop
  have rc : Continuous right := by dsimp [right]; fun_prop
  have hd (t : ℝ) : HasDerivAt h (right t - left t) t := by
    apply (((Real.hasDerivAt_cos t).const_mul a).mul
      ((derivative _).comp t ((Real.hasDerivAt_sin t).const_mul a))).congr_deriv
    dsimp [right, left]
    ring
  have angle := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun t _ => hd t) ((rc.sub lc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (rc.intervalIntegrable _ _)
    (lc.intervalIntegrable _ _)] at angle
  have periodic : h (2 * Real.pi) = h 0 := by simp [h]
  rw [periodic, sub_self, sub_eq_zero] at angle
  exact angle.symm

/-- A second circular moment identity converts the difference between
tangential and normal directional pressure into a nonnegative fourth-power
weighted Hessian. Summing over the two tangent directions gives three
times the difference between scalar and normal pressure. -/
theorem angular_pressure_deficit (a : ℝ) (g dg ddg : ℝ → ℝ)
    (first : ∀ x, HasDerivAt g (dg x) x) (second : ∀ x, HasDerivAt dg (ddg x) x)
    (regular : Continuous ddg) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      ((a * Real.sin t) ^ 2 - (a * Real.cos t) ^ 2) * g (a * Real.sin t)) =
    ∫ t in (0 : ℝ)..(2 * Real.pi), (a * Real.cos t) ^ 4 / 3 * ddg (a * Real.sin t) := by
  let u := fun t => a * Real.cos t
  let w := fun t => a * Real.sin t
  let h := fun t => u t * w t * g (w t) + (u t) ^ 3 / 3 * dg (w t)
  let left := fun t => ((w t) ^ 2 - (u t) ^ 2) * g (w t)
  let right := fun t => (u t) ^ 4 / 3 * ddg (w t)
  have gc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (first x).continuousAt)
  have lc : Continuous left := by dsimp [left, w, u]; fun_prop
  have rc : Continuous right := by dsimp [right, w, u]; fun_prop
  have hd (t : ℝ) : HasDerivAt h (right t - left t) t := by
    have hu := (Real.hasDerivAt_cos t).const_mul a
    have hw := (Real.hasDerivAt_sin t).const_mul a
    apply ((((hu.mul hw).mul ((first _).comp t hw)).add
      (((hu.pow 3).div_const 3).mul ((second _).comp t hw)))).congr_deriv
    dsimp [right, left, w, u]
    ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun t _ => hd t) ((rc.sub lc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (rc.intervalIntegrable _ _) (lc.intervalIntegrable _ _)] at hI
  have periodic : h (2 * Real.pi) = h 0 := by simp [h, u, w]
  rw [periodic, sub_self, sub_eq_zero] at hI
  exact hI.symm

/-- The normal force is at least three times the minimum principal
curvature times the scalar-to-normal pressure deficit, as an inequality
of the actual angular integrals. Here `z` denotes the squared normal
cosine, and `a,d` are the principal diagonal Hessian entries. -/
theorem force_pressure_deficit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a d z : Ω → ℝ} {κ k₁ k₂ : ℝ} (curved : 0 ≤ κ) (hk₁ : κ ≤ k₁) (hk₂ : κ ≤ k₂)
    (hs : ∀ᵐ x ∂μ, 0 ≤ z x ∧ z x ≤ 1 ∧ 0 ≤ a x ∧ 0 ≤ d x)
    (finiteD : Integrable (fun x => z x ^ 2 / 3 * (a x + d x)) μ)
    (finiteF : Integrable (fun x => z x * (k₁ * a x + k₂ * d x)) μ) :
    3 * κ * (∫ x, z x ^ 2 / 3 * (a x + d x) ∂μ) ≤
      ∫ x, z x * (k₁ * a x + k₂ * d x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (finiteD.const_mul _) finiteF
  filter_upwards [hs] with x hx
  obtain ⟨z0, z1, ha, hd⟩ := hx
  have sq : z x ^ 2 ≤ z x := by nlinarith only [mul_nonneg z0 (sub_nonneg.mpr z1)]
  have curv : κ * (a x + d x) ≤ k₁ * a x + k₂ * d x := by
    linarith only [mul_le_mul_of_nonneg_right hk₁ ha, mul_le_mul_of_nonneg_right hk₂ hd]
  have bound := (mul_le_mul_of_nonneg_right sq (mul_nonneg curved (add_nonneg ha hd))).trans
    (mul_le_mul_of_nonneg_left curv z0)
  nlinarith only [bound]

/-- A positive semidefinite two-by-two angular Hessian is zero if its
contraction with positive principal curvatures vanishes. All entries are
written in an orthonormal principal frame. -/
theorem elliptic_hessian_zero {k₁ k₂ a b d : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (minor : b ^ 2 ≤ a * d)
    (balance : k₁ * a + k₂ * d = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have h₁ : k₁ * a = 0 := by nlinarith only [balance, mul_nonneg hk₁.le ha, mul_nonneg hk₂.le hd]
  have h₂ : k₂ * d = 0 := by linarith only [balance, h₁]
  have za := (mul_eq_zero.mp h₁).resolve_left (ne_of_gt hk₁)
  have zd := (mul_eq_zero.mp h₂).resolve_left (ne_of_gt hk₂)
  exact ⟨za, by nlinarith only [minor, za, zd, sq_nonneg b], zd⟩

/-- With a positive curvature pair, an integrable convex angular Hessian
cannot cancel across momentum directions. The zero weighted slope forces
all its entries to vanish almost everywhere for the positive angular
measure, including its strictly positive interior weight. -/
theorem convex_hessian_zero_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b d : Ω → ℝ} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (psd : ∀ᵐ x ∂μ, 0 ≤ a x ∧ 0 ≤ d x ∧ b x ^ 2 ≤ a x * d x)
    (finite : Integrable (fun x => k₁ * a x + k₂ * d x) μ)
    (balance : (∫ x, k₁ * a x + k₂ * d x ∂μ) = 0) :
    ∀ᵐ x ∂μ, a x = 0 ∧ b x = 0 ∧ d x = 0 := by
  have pos : 0 ≤ᵐ[μ] (fun x => k₁ * a x + k₂ * d x) := by
    filter_upwards [psd] with x hx
    exact add_nonneg (mul_nonneg hk₁.le hx.1) (mul_nonneg hk₂.le hx.2.1)
  have eq := (integral_eq_zero_iff_of_nonneg_ae pos finite).mp balance
  filter_upwards [psd, eq] with x hx heq
  exact elliptic_hessian_zero hk₁ hk₂ hx.1 hx.2.1 hx.2.2 heq

/-- Vanishing disk Hessian recovers a genuine affine pressure law on the
convex disk. This derivative formulation also applies in a tangent space
before choosing its orthonormal coordinates. -/
theorem affine_on_convex_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (conv : Convex ℝ S) (f : E → ℝ) (grad : E → E →L[ℝ] ℝ)
    (first : ∀ z ∈ S, HasFDerivWithinAt f (grad z) S z)
    (second : ∀ z ∈ S, HasFDerivWithinAt grad (0 : E →L[ℝ] (E →L[ℝ] ℝ)) S z)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y - f x = grad x (y - x) := by
  have same (w : E) (hw : w ∈ S) : grad w = grad x := by
    have h := conv.norm_image_sub_le_of_norm_hasFDerivWithin_le second
      (C := 0) (fun _ _ => by simp) hx hw
    simpa [sub_eq_zero] using h
  have h := conv.norm_image_sub_le_of_norm_hasFDerivWithin_le' first
    (φ := grad x) (C := 0) (fun w hw => by simp [same w hw]) hx hy
  simpa [sub_eq_zero] using h

/-- The norm squared of a finite Fourier sum is bounded by the number of
its terms times the sum of squared coefficient norms. This pointwise
bound can be combined with orthogonality of the distinct characters. -/
theorem fourier_mode_bound {ι : Type*} (s : Finset ι) (c phase : ι → ℂ)
    (unit : ∀ i ∈ s, ‖phase i‖ = 1) :
    ‖∑ i ∈ s, c i * phase i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have tri := norm_sum_le s (fun i => c i * phase i)
  have norms : (∑ i ∈ s, ‖c i * phase i‖) = ∑ i ∈ s, ‖c i‖ := by
    exact Finset.sum_congr rfl (fun i hi => by rw [norm_mul, unit i hi, mul_one])
  rw [norms] at tri
  have squares := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖c i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (by simpa using squares)

/-- A Fourier concentration estimate and zero mean give a quantitative
lower bound on the positive superlevel area, by integrating the actual
squared and absolute amplitudes on a probability space. -/
theorem positive_patch_area {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) {M D : ℝ} (top : 0 < M) (count : 0 < D)
    (hbound : ∀ x, |f x| ≤ M) (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (mean : (∫ x, f x ∂μ) = 0) (modes : M ^ 2 ≤ D * ∫ x, f x ^ 2 ∂μ)
    (patch : MeasurableSet {x | M / (4 * D) < f x}) :
    1 / (4 * D) ≤ μ.real {x | M / (4 * D) < f x} := by
  let S := {x | M / (4 * D) < f x}
  let ind := S.indicator (fun _ : Ω => (1 : ℝ))
  have hi : Integrable ind μ := (integrable_const _).indicator patch
  have cap := integral_mono hf2 (hf.abs.const_mul M) (fun x => by
    change (f x) ^ 2 ≤ M * |f x|
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _))
  rw [integral_const_mul, integral_abs_eq_two_mul_integral_posPart_sub_integral hf,
    mean, sub_zero] at cap
  have partI : Integrable (fun x => (f x)⁺) μ := by
    simpa [PosPart.posPart] using hf.real_toNNReal
  have split := integral_mono partI ((integrable_const (M / (4 * D))).add (hi.const_mul M))
    (fun x => by
      change max (f x) 0 ≤ M / (4 * D) + M * ind x
      by_cases h : x ∈ S
      · have one : ind x = 1 := by exact indicator_of_mem h _
        rw [one, mul_one]
        exact (max_le ((le_abs_self _).trans (hbound x)) top.le).trans
          (by linarith [show 0 ≤ M / (4 * D) by positivity])
      · have zero : ind x = 0 := by exact indicator_of_notMem h _
        rw [zero, mul_zero, add_zero]
        exact max_le (le_of_not_gt h) (by positivity))
  change (∫ x, (f x)⁺ ∂μ) ≤ ∫ x, M / (4 * D) + M * ind x ∂μ at split
  rw [integral_add (integrable_const _) (hi.const_mul M), integral_const,
    integral_const_mul] at split
  have mass : (∫ x, ind x ∂μ) = μ.real S := by exact integral_indicator_one patch
  rw [mass] at split
  have univ : μ.real univ = 1 := by simp [MeasureTheory.measureReal_def]
  rw [univ, one_smul] at split
  change 1 / (4 * D) ≤ μ.real S
  have e1 := modes.trans (mul_le_mul_of_nonneg_left cap count.le)
  have e2 := e1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left split (by norm_num : (0 : ℝ) ≤ 2)) top.le)
    count.le)
  field_simp [ne_of_gt count] at e2 ⊢
  linarith only [e2]

/-- Explicit positive determinant for the unnormalized second fundamental
form of the actual packet. The component estimates use its exported
Fourier coefficient enclosures and the exact bent graph formulas. -/
theorem certified_weak_ellipticity {ε f a b d : ℝ} (pos : 0 < ε)
    (small : ε ≤ 1 / 10 ^ 15) (level : 3 * 10 ^ 10 / 208 ≤ f)
    (meridional : 99 / 100 ≤ a) (mixed : |b| ≤ 4 * 10 ^ 10 * ε)
    (axial : |d - ε * f| ≤ 8 * 10 ^ 22 * ε ^ 2) :
    0 < a * d - b ^ 2 := by
  have sq := mul_le_mul_of_nonneg_right small pos.le
  have amp := mul_le_mul_of_nonneg_left level pos.le
  have err := (abs_le.mp axial).1
  have hd : 6 * 10 ^ 7 * ε ≤ d := by nlinarith only [sq, amp, err, pos]
  have hab := mul_le_mul meridional hd (by positivity) (by linarith : 0 ≤ a)
  have off := pow_le_pow_left₀ (abs_nonneg b) mixed 2
  rw [sq_abs] at off
  nlinarith only [sq, hab, off, pos]

/-- The N220 wall graph has at most 52 complex frequencies. A uniform
relative area density of 99 percent transfers the parameter area to the
physical material. The 104 MW/m² normal-pressure floor on this part alone
costs at least 495 kW/m² averaged over the whole wall. -/
theorem weak_wall_heat_floor {param material heat : ℝ} (elliptic : 1 / (4 * 52 : ℝ) ≤ param)
    (area : 99 / 100 * param ≤ material) (gross : 104000000 * material ≤ heat) :
    495000 ≤ heat := by linarith

/-- The 495 kW/m² mean follows from the existing native operating wall
moments on a physical material aperture of the actual lower-bounded area. -/
theorem convex_operating_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (w : Ω → PlasmaLean.Design.HarmonicPulseWallExclusion.WallMoments)
    {S : Set Ω} (meas : MeasurableSet S) (area : 99 / (100 * 208 : ℝ) ≤ μ.real S)
    (readout : ∀ x ∈ S, (w x).normal = (w x).scalar ∧ 429000 ≤ (w x).scalar)
    (positive : ∀ x, 0 ≤ (w x).gross) (finite : Integrable (fun x => (w x).gross) μ) :
    495000 ≤ ∫ x, (w x).gross ∂μ := by
  let ind := S.indicator (fun _ : Ω => (1 : ℝ))
  have hi : Integrable ind μ := (integrable_const _).indicator meas
  have bound := integral_mono (hi.const_mul 104000000) finite (fun x => by
    change 104000000 * ind x ≤ (w x).gross
    by_cases hx : x ∈ S
    · have one : ind x = 1 := by exact indicator_of_mem hx _
      rw [one, mul_one]
      obtain ⟨eq, hot⟩ := readout x hx
      have f := hot.trans_eq eq.symm
      have h :=
        (PlasmaLean.Design.HarmonicPulseWallExclusion.relative_incidence (w x) f).2 eq.symm.le
      linarith only [f, h]
    · have zero : ind x = 0 := by exact indicator_of_notMem hx _
      simpa [zero] using positive x)
  rw [integral_const_mul] at bound
  have mass : (∫ x, ind x ∂μ) = μ.real S := by exact integral_indicator_one meas
  rw [mass] at bound
  linarith only [bound, area]

/-- An explicit positive force tolerance still implies more than 100 MW/m²
instantaneous gross power at a nominally loaded elliptic material point.
The general curvature versus pressure-deficit inequality is the input. -/
theorem tolerant_local_power (w : PlasmaLean.Design.HarmonicPulseWallExclusion.WallMoments)
    {κ force : ℝ} (curved : 0 < κ) (loading : 480000 ≤ w.scalar)
    (response : 3 * κ * (w.scalar - w.normal) ≤ force) (tolerance : force ≤ 150000 * κ) :
    100453053 < w.gross := by
  have prod := response.trans tolerance
  have maxDef : w.scalar - w.normal ≤ 50000 := by
    apply le_of_mul_le_mul_right (a := 3 * κ) (by linarith only [prod]) (by positivity)
  have floor : 429000 ≤ w.normal := by linarith only [maxDef, loading]
  have ratio : 429000 * w.scalar ≤ 481000 * w.normal := by linarith only [maxDef, loading]
  have h := (PlasmaLean.Design.HarmonicPulseWallExclusion.relative_incidence w floor).1 ratio
  linarith only [h, floor]

end PlasmaLean.Design.ConvexAngularPressure
