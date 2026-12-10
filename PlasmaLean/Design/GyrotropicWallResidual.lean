/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.KineticWallImpulse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Quantitative gyrotropy defects at a specular wall

Four azimuthal probes detect the pitch derivative of the gyroaverage. A finite
Fourier packet supplies a positive-area curvature test, and low incident power
forces small normal stress on most of that set.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GyrotropicWallResidual
open MeasureTheory Set

/-- Signed projection of the two transverse signs. -/
def mixed (f : ℝ → ℝ → ℝ) : ℝ :=
  (f 1 1 - f 1 (-1) - f (-1) 1 + f (-1) (-1)) / 4

theorem extract_mixed (a b c d e f : ℝ) :
    mixed (fun u w => a + b * u + c * w + d * u ^ 2 + e * u * w + f * w ^ 2) = e := by
  unfold mixed
  ring

theorem probe_bound {f : ℝ → ℝ → ℝ} {M : ℝ}
    (h₁ : |f 1 1| ≤ M) (h₂ : |f 1 (-1)| ≤ M)
    (h₃ : |f (-1) 1| ≤ M) (h₄ : |f (-1) (-1)| ≤ M) : |mixed f| ≤ M := by
  rcases abs_le.mp h₁ with ⟨a, b⟩
  rcases abs_le.mp h₂ with ⟨c, d⟩
  rcases abs_le.mp h₃ with ⟨e, g⟩
  rcases abs_le.mp h₄ with ⟨h, i⟩
  unfold mixed
  apply abs_le.mpr
  constructor <;> linarith

/-- Angular integration by parts for one momentum shell. -/
theorem angular_parts {G G' : ℝ → ℝ} (hc : ContinuousOn G (uIcc (-1) 1))
    (hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (G' x) x)
    (hi : IntervalIntegrable G' volume (-1) 1) :
    (∫ x in (-1 : ℝ)..1, (3 * x ^ 2 - 1) * G x) = ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) * G' x := by
  have diff (x : ℝ) : HasDerivAt (fun y : ℝ => y * (1 - y ^ 2)) (1 - 3 * x ^ 2) x := by
    have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).pow 2).const_sub 1)
    convert h using 1
    · rfl
    · simp; ring
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1) (u := fun x : ℝ => x * (1 - x ^ 2)) (u' := fun x => 1 - 3 * x ^ 2)
    (v := G) (v' := G') (by fun_prop) hc (fun x _ => diff x)
    (by norm_num; exact fun x hx₁ hx₂ => hd x ⟨hx₁, hx₂⟩)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi
  norm_num at parts
  simp_rw [show ∀ x : ℝ, (3 * x ^ 2 - 1) * G x = -((1 - 3 * x ^ 2) * G x) by intro x; ring]
  rw [intervalIntegral.integral_neg]
  linarith

/-- The signed kinetic projection may be integrated against the species,
momentum and pitch measure; a positive envelope bounds its magnitude. -/
theorem integrated_residual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f envelope : X → ℝ} {κ p normal transverse : ℝ}
    (hf : Integrable f μ) (he : Integrable envelope μ)
    (bound : ∀ᵐ x ∂μ, |f x| ≤ envelope x)
    (moment : κ * (p - (normal + transverse) / 2) = ∫ x, f x ∂μ) :
    |κ| * |p - (normal + transverse) / 2| ≤ ∫ x, envelope x ∂μ := by
  rw [← abs_mul, moment]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hf.abs he bound)

/-- Squaring a 26-mode packet costs at most 52 times its Parseval energy. -/
theorem packet_cap (a c : Fin 26 → ℝ) (hc : ∀ i, (c i) ^ 2 ≤ 1) :
    (∑ i, a i * c i) ^ 2 ≤ 52 * ((∑ i, (a i) ^ 2) / 2) := by
  have h : ∑ i, (c i) ^ 2 ≤ 26 := by
    calc
      _ ≤ ∑ _i : Fin 26, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hc i)
      _ = _ := by norm_num
  have positive : 0 ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have factor := mul_le_mul_of_nonneg_left h positive
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
  linarith

/-- A mean-one squared field capped by 52 retains at least 3/207 of
coordinate area above one quarter of its mean. -/
theorem curvature_patch_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set X) (hA : MeasurableSet A) (f : X → ℝ)
    (hf : Integrable f μ) (mean : (∫ x, f x ∂μ) = 1)
    (cap : ∀ x, f x ≤ 52) (small : ∀ x ∉ A, f x ≤ 1 / 4) :
    (3 / 207 : ℝ) ≤ μ.real A := by
  have bonus := (integrable_const (207 / 4 : ℝ) : Integrable _ μ).indicator hA
  have point (x : X) : f x ≤ (1 / 4 : ℝ) + A.indicator (fun _ => (207 / 4 : ℝ)) x := by
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      linarith only [cap x]
    · simpa [hx] using small x hx
  have h := integral_mono hf ((integrable_const (1 / 4 : ℝ)).add bonus) point
  rw [mean] at h
  change 1 ≤ ∫ x, (1 / 4 : ℝ) + A.indicator (fun _ => (207 / 4 : ℝ)) x ∂μ at h
  simp only [integral_add (integrable_const (1 / 4 : ℝ)) bonus, integral_const,
    integral_indicator_const _ hA, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul] at h
  change 3 / 207 ≤ (μ A).toReal
  linarith

/-- A fourth moment estimate for the explicit packet gives a stronger
area bound. Here f is its squared field divided by the mean square. -/
theorem fourth_moment_patch {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : Set X) (hA : MeasurableSet A) (f : X → ℝ)
    (hf : Integrable f μ) (hs : Integrable (fun x => (f x) ^ 2) μ)
    (mean : (∫ x, f x ∂μ) = 1) (fourth : (∫ x, (f x) ^ 2 ∂μ) ≤ 5.51)
    (small : ∀ x ∉ A, f x ≤ 1 / 4) : 0.102 < μ.real A := by
  have bonus := (integrable_const (7.35 ^ 2 : ℝ) : Integrable _ μ).indicator hA
  have point (x : X) :
      14.7 * f x ≤ (f x) ^ 2 + A.indicator (fun _ => (7.35 ^ 2 : ℝ)) x + 3.675 := by
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      nlinarith only [sq_nonneg (f x - 7.35)]
    · simp only [indicator_of_notMem hx, add_zero]
      linarith only [small x hx, sq_nonneg (f x)]
  have h := integral_mono (hf.const_mul 14.7) ((hs.add bonus).add (integrable_const 3.675)) point
  change (∫ x, 14.7 * f x ∂μ) ≤
    ∫ x, (f x) ^ 2 + A.indicator (fun _ => (7.35 ^ 2 : ℝ)) x + 3.675 ∂μ at h
  have hsum : Integrable (fun x => (f x) ^ 2 + A.indicator (fun _ => (7.35 ^ 2 : ℝ)) x) μ :=
    hs.add bonus
  rw [integral_const_mul, mean, integral_add hsum (integrable_const (3.675 : ℝ)),
    integral_add hs bonus, integral_indicator_const _ hA, integral_const] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul] at h
  change 0.102 < (μ A).toReal
  linarith

/-- The wall stress fraction and curvature set use the same physical
area probability. The stress cut costs at most 0.35% of the full area. -/
theorem low_stress_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A bad : Set X) (hb : MeasurableSet bad)
    (P : X → ℝ) (hP : Integrable P μ) (pos : ∀ x, 0 ≤ P x)
    (stress : (∫ x, P x ∂μ) ≤ 0.00035) (high : ∀ x ∈ bad, 0.1 ≤ P x) :
    μ.real A - 0.0035 ≤ μ.real (A \ bad) := by
  have small := (integrable_const (0.1 : ℝ) : Integrable _ μ).indicator hb
  have point (x : X) : bad.indicator (fun _ => (0.1 : ℝ)) x ≤ P x := by
    by_cases hx : x ∈ bad
    · simpa [hx] using high x hx
    · simpa [hx] using pos x
  have cmp := integral_mono small hP point
  rw [integral_indicator_const _ hb, smul_eq_mul] at cmp
  have sub := measureReal_mono (μ := μ) (s₁ := A ∩ bad) (s₂ := bad) inter_subset_right
  have split := measureReal_inter_add_sdiff (μ := μ) (s := A) hb
  linarith

theorem overlap_constants :
    (0.0108 : ℝ) < 0.99 * (3 / 207) - 0.0035 ∧ (0.0974 : ℝ) < 0.99 * 0.102 - 0.0035 := by
  norm_num

/-- Uniform control of the shape remainder transfers the leading packet
bound to physical curvature, expressed in minor-radius units. -/
theorem curvature_lower {ε F K : ℝ} (positive : 0 < ε) (patch : 13 ≤ |F|)
    (error : |ε * F - K| ≤ ε) : 12 * ε ≤ |K| := by
  have tri := abs_sub_le (ε * F) K 0
  simp only [sub_zero, abs_mul, abs_of_pos positive] at tri
  have lower := mul_le_mul_of_nonneg_left patch positive.le
  linarith

/-- Every point on the overlap needs a transverse stress separation or a
quantified transport derivative of the nongyrotropic part. -/
theorem point_dichotomy {p normal transverse κ R scale : ℝ}
    (hp : 0 ≤ p) (hn : normal ≤ 0.1 * p) (hk : 12 * scale ≤ |κ|)
    (defect : |κ| * |p - (normal + transverse) / 2| ≤ R) :
    (p ≤ transverse ∧ 0.9 * p ≤ transverse - normal) ∨ 5.4 * p * scale ≤ R := by
  by_cases ht : p ≤ transverse
  · exact Or.inl ⟨ht, by linarith⟩
  right
  have stress : 0.45 * p ≤ |p - (normal + transverse) / 2| :=
    (show 0.45 * p ≤ p - (normal + transverse) / 2 by linarith).trans (le_abs_self _)
  have prod := mul_le_mul hk stress (by linarith : 0 ≤ 0.45 * p) (abs_nonneg _)
  linarith

/-- At one qualifying operating readout on the certified Fourier packet,
there is a measurable wall patch of the stated area with either the
stress or the kinetic transport defect at every point. The stress is
divided by the uniform pressure when specifying the area-mean bound. -/
theorem operating_patch {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (κ normal transverse R : X → ℝ) (p scale : ℝ)
    (hp : 0 < p) (hn : ∀ x, 0 ≤ normal x) (hm : Measurable normal)
    (hi : Integrable (fun x => normal x / p) μ)
    (stress : (∫ x, normal x / p ∂μ) ≤ 0.00035)
    (area : 0.99 * 0.102 ≤ μ.real A) (curv : ∀ x ∈ A, 2.9e9 * scale ≤ |κ x|)
    (defect : ∀ x ∈ A, |κ x| * |p - (normal x + transverse x) / 2| ≤ R x) :
    ∃ S : Set X, MeasurableSet S ∧ 0.0974 < μ.real S ∧ ∀ x ∈ S,
      0.9 * p ≤ transverse x - normal x ∨ 1.305e9 * p * scale ≤ R x := by
  let bad := {x | 0.1 * p < normal x}
  have hb : MeasurableSet bad := measurableSet_lt measurable_const hm
  have high (x) (hx : x ∈ bad) : 0.1 ≤ normal x / p := (le_div_iff₀ hp).mpr hx.le
  have size := low_stress_overlap μ A bad hb (fun x => normal x / p) hi
    (fun x => div_nonneg (hn x) hp.le) stress high
  refine ⟨A \ bad, hA.diff hb, by linarith only [size, area, overlap_constants.2], ?_⟩
  intro x hx
  have low : normal x ≤ 0.1 * p := le_of_not_gt hx.2
  have hk : 12 * (2.9e9 * scale / 12) ≤ |κ x| := by linarith only [curv x hx.1]
  rcases point_dichotomy hp.le low hk (defect x hx.1) with h | h
  · exact Or.inl h.2
  · exact Or.inr (by linarith only [h])

end PlasmaLean.Design.GyrotropicWallResidual
