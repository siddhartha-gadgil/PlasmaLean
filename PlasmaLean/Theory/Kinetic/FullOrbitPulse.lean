/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.FullOrbit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite full-orbit excursion in a bent toroidal guide

The comparison field in cylindrical coordinates is `(C/R) eφ`. Write `k = q C`, of either
sign. The two non-guide force components `fR,fZ` are in newtons, with the cylindrical
inertial term entered separately. The exact corrected meridional position is
`(R - R pZ/k, Z + R pR/k)`. The result applies to classical or relativistic momentum.
It requires the cylindrical Lorentz equations on the tested interval and bounds on the
actual fields and particle momenta there. A physical wall clearance is a further input.
-/

public section
noncomputable section
namespace PlasmaLean.Kinetic.FullOrbitPulse

open Set WithLp

/-- Meridional coordinates in the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Physical radial and vertical components of a meridional vector. -/
@[expose] def pair (R Z : ℝ) : Plane := toLp 2 ![R, Z]

private theorem norm_pair_sq (x y : ℝ) : ‖pair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pair, Fin.sum_univ_two, sq_abs]

private theorem pair_hasDerivAt {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => pair (x s) (y s)) (pair dx dy) t := by
  have h : HasDerivAt (fun s => ![x s, y s]) ![dx, dy] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hx, hy]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

/-- Corrected meridional position for an inverse-radius toroidal field, in metres. -/
@[expose] def center (k R Z pR pZ : ℝ) : Plane := pair (R - R * pZ / k) (Z + R * pR / k)

/-- Signed curvature contribution to the velocity of the corrected position. -/
@[expose] def curvature (k vR vφ pR pφ pZ : ℝ) : Plane :=
  pair (-(vR * pZ) / k) ((vR * pR + vφ * pφ) / k)

/-- Velocity contribution of the non-guide physical force. -/
@[expose] def residual (k R fR fZ : ℝ) : Plane := pair (-(R * fZ) / k) (R * fR / k)

/-- Exact full-orbit cancellation in cylindrical momentum coordinates. The derivative of
radial momentum includes `pφ vφ/R` from the rotating basis. -/
theorem center_hasDerivAt {k t vR vφ vZ pφ fR fZ : ℝ} {R Z pR pZ : ℝ → ℝ}
    (hk : k ≠ 0) (hR : R t ≠ 0) (dR : HasDerivAt R vR t) (dZ : HasDerivAt Z vZ t)
    (dpR : HasDerivAt pR (fR - k * vZ / R t + pφ * vφ / R t) t)
    (dpZ : HasDerivAt pZ (fZ + k * vR / R t) t) :
    HasDerivAt (fun s => center k (R s) (Z s) (pR s) (pZ s))
      (curvature k vR vφ (pR t) pφ (pZ t) + residual k (R t) fR fZ) t := by
  convert pair_hasDerivAt (dR.sub ((dR.mul dpZ).div_const k))
    (dZ.add ((dR.mul dpR).div_const k)) using 1
  · funext u
    rfl
  · ext i
    fin_cases i <;> simp [curvature, residual, pair] <;> field_simp [hk, hR] <;> ring

/-- The logarithmic radial coordinate is the normalized canonical vertical momentum
of the comparison guide. Only the nonguide vertical force enters its derivative. -/
theorem log_radius_hasDerivAt {k t vR fZ : ℝ} {R pZ : ℝ → ℝ}
    (hk : k ≠ 0) (hR : R t ≠ 0) (dR : HasDerivAt R vR t)
    (dpZ : HasDerivAt pZ (fZ + k * vR / R t) t) :
    HasDerivAt (fun s => Real.log (R s) - pZ s / k) (-(fZ / k)) t := by
  convert (dR.log hR).sub (dpZ.div_const k) using 1
  field_simp [hk, hR]
  ring

/-- The curvature numerator has Euclidean norm at most `|v| |p|`. -/
theorem curvature_bound {k vR vφ vZ pR pφ pZ V P : ℝ} (hk : k ≠ 0)
    (hV : 0 ≤ V) (hP : 0 ≤ P) (hv : vR ^ 2 + vφ ^ 2 + vZ ^ 2 ≤ V ^ 2)
    (hp : pR ^ 2 + pφ ^ 2 + pZ ^ 2 ≤ P ^ 2) :
    ‖curvature k vR vφ pR pφ pZ‖ ≤ V * P / |k| := by
  have hs : (vR * pZ) ^ 2 + (vR * pR + vφ * pφ) ^ 2 ≤ V ^ 2 * P ^ 2 := by
    have hs1 := mul_le_mul hv hp (by positivity) (sq_nonneg V)
    nlinarith only [hs1, sq_nonneg (vR * pφ - vφ * pR), sq_nonneg (vφ * pZ),
      sq_nonneg (vZ * pR), sq_nonneg (vZ * pφ), sq_nonneg (vZ * pZ)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [curvature, norm_pair_sq, div_pow, neg_sq, sq_abs, mul_pow]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simpa only [mul_pow] using hs) (sq_nonneg k)

/-- The endpoint correction uses the meridional momentum and the local guide strength.
`P` bounds meridional momentum magnitude at that endpoint. -/
theorem center_offset {k R Z pR pZ P : ℝ} (hP : 0 ≤ P) (hp : pR ^ 2 + pZ ^ 2 ≤ P ^ 2) :
    ‖pair R Z - center k R Z pR pZ‖ ≤ |R| * P / |k| := by
  have he : pair R Z - center k R Z pR pZ = pair (R * pZ / k) (-(R * pR) / k) := by
    ext i
    fin_cases i <;> simp [center, pair]; ring
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [norm_pair_sq, div_pow, neg_sq, sq_abs, mul_pow]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg k)
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg R)]

/-- A bound on the meridional residual force turns into a corrected-position speed. -/
theorem residual_bound {k R fR fZ F : ℝ} (hF : 0 ≤ F) (hf : fR ^ 2 + fZ ^ 2 ≤ F ^ 2) :
    ‖residual k R fR fZ‖ ≤ |R| * F / |k| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [residual, norm_pair_sq, div_pow, neg_sq, sq_abs, mul_pow]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg k)
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg R)]

/-- Integrating the corrected-position speed gives a Euclidean excursion estimate for
the full particle. This version allows separate initial and final Larmor widths. -/
theorem excursion {x g g' : ℝ → Plane} {T t speed initialWidth finalWidth : ℝ}
    (ht : t ∈ Icc 0 T) (hg : ∀ s ∈ Icc 0 T, HasDerivAt g (g' s) s)
    (hbound : ∀ s ∈ Icc 0 T, ‖g' s‖ ≤ speed)
    (hin : ‖x 0 - g 0‖ ≤ initialWidth) (hout : ‖x t - g t‖ ≤ finalWidth) :
    ‖x t - x 0‖ ≤ initialWidth + finalWidth + speed * t := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hg s hs).hasDerivWithinAt)
    (fun s hs => hbound s (Ico_subset_Icc_self hs)) t ht
  have h1 := norm_sub_le (x t - g t) (x 0 - g 0)
  have h2 := norm_add_le ((x t - g t) - (x 0 - g 0)) (g t - g 0)
  have he : ((x t - g t) - (x 0 - g 0)) + (g t - g 0) = x t - x 0 := by abel
  rw [he] at h2
  linarith only [h1, h2, h, hin, hout]

/-- Direct finite-orbit test on one interval. The widths and the two speed bounds can
be supplied using `center_offset`, `curvature_bound` and `residual_bound`. In particular
the curvature certificate can use a joint energy cap for momentum times speed. -/
theorem cylindrical_excursion {T t k width drift forcing : ℝ}
    {R Z pR pφ pZ vR vφ vZ fR fZ : ℝ → ℝ} (hk : k ≠ 0) (ht : t ∈ Icc 0 T)
    (heq : ∀ s ∈ Icc 0 T, R s ≠ 0 ∧ HasDerivAt R (vR s) s ∧ HasDerivAt Z (vZ s) s ∧
      HasDerivAt pR (fR s - k * vZ s / R s + pφ s * vφ s / R s) s ∧
      HasDerivAt pZ (fZ s + k * vR s / R s) s)
    (hc : ∀ s ∈ Icc 0 T, ‖curvature k (vR s) (vφ s) (pR s) (pφ s) (pZ s)‖ ≤ drift)
    (hf : ∀ s ∈ Icc 0 T, ‖residual k (R s) (fR s) (fZ s)‖ ≤ forcing)
    (hw : ∀ s ∈ Icc 0 T, ‖pair (R s) (Z s) - center k (R s) (Z s) (pR s) (pZ s)‖ ≤ width) :
    ‖pair (R t) (Z t) - pair (R 0) (Z 0)‖ ≤ 2 * width + (drift + forcing) * t := by
  let g s := center k (R s) (Z s) (pR s) (pZ s)
  let dg s := curvature k (vR s) (vφ s) (pR s) (pφ s) (pZ s) + residual k (R s) (fR s) (fZ s)
  have hg : ∀ s ∈ Icc 0 T, HasDerivAt g (dg s) s := by
    intro s hs
    obtain ⟨hr, dr, dz, dpr, dpz⟩ := heq s hs
    exact center_hasDerivAt hk hr dr dz dpr dpz
  have hd : ∀ s ∈ Icc 0 T, ‖dg s‖ ≤ drift + forcing :=
    fun s hs => (norm_add_le _ _).trans (add_le_add (hc s hs) (hf s hs))
  rw [two_mul]
  exact excursion (x := fun s => pair (R s) (Z s)) ht hg hd
    (hw 0 ⟨le_rfl, ht.1.trans ht.2⟩) (hw t ht)

/-- A conservative SI fixture for the 16-second reference. The inputs are one endpoint
width (m), the maximum speed (m/s), the relative field error and the curvature speed. -/
theorem sixteen_second_margin {width speed error curvatureSpeed : ℝ}
    (hw : width ≤ 0.01502) (hv : speed ≤ 3e8) (he : error ≤ 1e-12) (he0 : 0 ≤ error)
    (hc : curvatureSpeed ≤ 0.000018) :
    2 * width + 16 * (speed * error + curvatureSpeed) < 0.036 := by
  have hr := mul_le_mul hv he he0 (by norm_num : (0 : ℝ) ≤ 3e8)
  linarith only [hw, hr, hc]

/-- The higher energy cutoff used for the retained-energy fraction allows a slightly
larger orbit width and curvature speed when the relative field error is smaller. -/
theorem sixteen_second_heat_margin {width speed error curvatureSpeed : ℝ}
    (hw : width ≤ 0.01660) (hv : speed ≤ 3e8) (he : error ≤ 1e-13) (he0 : 0 ≤ error)
    (hc : curvatureSpeed ≤ 0.000022) :
    2 * width + 16 * (speed * error + curvatureSpeed) < 0.0341 := by
  have hr := mul_le_mul hv he he0 (by norm_num : (0 : ℝ) ≤ 3e8)
  linarith only [hw, hr, hc]

end PlasmaLean.Kinetic.FullOrbitPulse
