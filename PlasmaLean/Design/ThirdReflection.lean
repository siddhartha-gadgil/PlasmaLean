/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GrazingNotch
import Mathlib.Tactic

/-! # Third specular compatibility on a pressure-bearing torus

The geometric input uses the inward shape operator and the surface Laplacian
div grad. The integrated identity is tested against its trace.
-/

public section
namespace PlasmaLean.Design.ThirdReflection

open MeasureTheory

/-- In the grazing plateau the odd equation at a transverse pitch fixes
the normal derivative of the first time derivative of the relaxation rate. -/
theorem plateau_rate {v defect rate : ℝ} (transverse : v ≠ 0) (distinct : defect ≠ 0)
    (reflection : v * rate * defect = 0) : rate = 0 :=
  (mul_eq_zero.mp ((mul_eq_zero.mp reflection).resolve_right distinct)).resolve_left transverse

/-- The angular integration by parts that converts a centered corrected
spectrum to the fourth-order tangential moment of its normal slope. -/
theorem tangential_slope (A g : ℝ → ℝ)
    (derivative : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt A (u * g u) u)
    (hA : Continuous A) (hg : Continuous g)
    (notched : (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * g u) = 0) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 2 * g u) =
      -(∫ u in (-1 : ℝ)..1, (3 * u ^ 2 - 1) * A u) := by
  have d (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun x => x * (1 - x ^ 2) * A x)
        ((1 - u ^ 2) * g u - (1 - u ^ 2) ^ 2 * g u - (3 * u ^ 2 - 1) * A u) u := by
    convert ((hasDerivAt_id' u).fun_mul
      (((hasDerivAt_id' u).fun_pow 2).const_sub 1)).fun_mul (derivative u hu) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), notched] at h
  norm_num at h
  linarith

/-- A pointwise majorant for the positive normal part of the anisotropy. -/
theorem incidence_weight {w K speed c u : ℝ} (energy : 0 ≤ K)
    (weight : 3 * w ≤ 2 * K) (pos : 0 ≤ speed) (limit : speed ≤ c)
    (angle : |u| ≤ 1) :
    3 * w * (speed * u) ^ 2 ≤ 2 * c * (K * speed * |u|) := by
  have hs : speed * |u| ≤ c := (mul_le_of_le_one_right pos angle).trans limit
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * K * speed * |u| by positivity)
  have e := mul_le_mul_of_nonneg_right weight (sq_nonneg (speed * u))
  nlinarith only [h, e, congrArg (fun z : ℝ => 2 * K * speed ^ 2 * z) (sq_abs u)]

/-- The stress anisotropy has strict sign even at the spin-only inertia cap.
The two moment inputs are the wall flux inequality and Cauchy--Schwarz. -/
theorem anisotropy_sign {p M Q normal total b : ℝ} (pressure : 480652 ≤ p)
    (mass : M ≤ 0.52) (heat : Q ≤ 600) (pos : 0 ≤ total)
    (cs : 3 * p ^ 2 ≤ M * total) (flux : 3 * normal ≤ 4 * 299792458 * Q)
    (anisotropy : 2 * b = 3 * normal - total) : b < -3e11 := by
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 480652) pressure 2
  linarith only [hp, cs, flux, heat, anisotropy, mul_le_mul_of_nonneg_right mass pos]

/-- Contracting the normal part of the divergence on parallel surfaces
leaves only the squared principal-curvature difference and the Laplacian. -/
theorem normal_divergence (k l b lap : ℝ) :
    -3 * b * (k ^ 3 + l ^ 3) - 5 / 2 * b * (k + l) * (k ^ 2 + l ^ 2) +
      3 / 4 * b * lap +
      (k + l) * b * (3 / 2 * (k ^ 2 + l ^ 2) + 5 / 4 * (k + l) ^ 2) =
    b / 4 * (3 * lap - 11 * (k + l) * (k - l) ^ 2) := by ring

/-- The two compatibility conditions force the surface equation at each
point, allowing an additional third derivative of normal stress. -/
theorem required_cubic {b κ gap lap rate D extra : ℝ} (rateZero : rate = 0)
    (pressure : D * rate = b / 4 * (3 * lap - 11 * κ * gap ^ 2) - extra) :
    extra = b / 4 * (3 * lap - 11 * κ * gap ^ 2) := by
  rw [rateZero, mul_zero] at pressure
  linarith

/-- Green's identity prices the additional cubic stress on a closed surface.
The geometric defect is strictly positive for every smooth embedded torus. -/
theorem integrated_price {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (κ gap lap extra : X → ℝ) {b grad : ℝ}
    (hLap : Integrable (fun x => κ x * lap x) μ)
    (hGap : Integrable (fun x => κ x ^ 2 * gap x ^ 2) μ)
    (green : (∫ x, κ x * lap x ∂μ) = -grad)
    (localLaw : ∀ x, extra x = b / 4 * (3 * lap x - 11 * κ x * gap x ^ 2)) :
    (∫ x, κ x * extra x ∂μ) =
      -b / 4 * (3 * grad + 11 * ∫ x, κ x ^ 2 * gap x ^ 2 ∂μ) := by
  have eq (x : X) : κ x * extra x =
      b / 4 * (3 * (κ x * lap x) - 11 * (κ x ^ 2 * gap x ^ 2)) := by
    rw [localLaw]
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_sub (hLap.const_mul _) (hGap.const_mul _),
    integral_const_mul, integral_const_mul, green]
  ring

/-- A constant nonzero curvature trace together with zero integrated
Gaussian curvature fixes the integral of the squared curvature gap. -/
theorem gauss_bonnet_gap {κ area gap gaussian : ℝ} (positive : 0 < area)
    (nonzero : κ ≠ 0) (torus : gaussian = 0)
    (identity : gap = κ ^ 2 * area - 4 * gaussian) : 0 < κ ^ 2 * gap := by
  rw [identity, torus, mul_zero, sub_zero]
  positivity

/-- Excludes the unmodified preparation, including any recalibration that
leaves its third normal stress derivative identically zero. -/
theorem no_uncorrected_launch {b grad bend : ℝ} (sign : b < -3e11)
    (geometry : 0 < 3 * grad + 11 * bend)
    (compatibility : (0 : ℝ) = -b / 4 * (3 * grad + 11 * bend)) : False := by
  have pos : 0 < -b / 4 := by linarith
  exact (mul_pos pos geometry).ne compatibility

/-- A pair of normalized angular bumps has unchanged shell count and a
specified nonzero second moment after subtracting their contributions. -/
theorem cubic_weights {low high w target : ℝ} (ordered : low < high) (weight : 0 < w) :
    let a := target / (w * (high - low))
    a + (-a) = 0 ∧ w * (a * high + (-a) * low) = target := by
  dsimp
  refine ⟨add_neg_cancel _, ?_⟩
  have d := sub_pos.mpr ordered
  field_simp
  ring

end PlasmaLean.Design.ThirdReflection
