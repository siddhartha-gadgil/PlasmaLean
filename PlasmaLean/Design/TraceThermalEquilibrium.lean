/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.PedestalEdgeTemperature
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# An exact scalar-pressure Maxwell–Vlasov front with collinear magnetic fields

A correction in the tangential momentum parallel to the field changes one
diagonal stress component while preserving the density of the transverse
Gaussian used for stress integrals. Positive translated mixtures restore
neutrality of the true Jüttner species. The companion note gives the
distribution, exact stationarity, Maxwell closure and wall limits.
-/

public section
noncomputable section
namespace PlasmaLean.Design.TraceThermalEquilibrium

open Real MeasureTheory ProbabilityTheory Set

/-- First logistic derivative with inverse width k; decreasing in the
signed canonical coordinate. -/
theorem logistic_slope (k x : ℝ) :
    HasDerivAt (fun a => sigmoid (-k * a))
      (-k * (sigmoid (-k * x) * (1 - sigmoid (-k * x)))) x := by
  convert! (hasDerivAt_sigmoid _).comp x ((hasDerivAt_id x).const_mul (-k)) using 1
  simp only [id_eq]
  ring

/-- Differentiating the polynomial first and second logistic derivatives
gives explicit second and third derivatives, including their signs. -/
theorem logistic_higher {g : ℝ → ℝ} {k x : ℝ}
    (slope : HasDerivAt g (-k * (g x * (1 - g x))) x) :
    HasDerivAt (fun a => -k * (g a * (1 - g a)))
        (k ^ 2 * g x * (1 - g x) * (1 - 2 * g x)) x ∧
      HasDerivAt (fun a => k ^ 2 * g a * (1 - g a) * (1 - 2 * g a))
        (-k ^ 3 * g x * (1 - g x) * (1 - 6 * g x * (1 - g x))) x := by
  constructor
  · convert! ((slope.mul (slope.const_sub 1)).const_mul (-k)) using 1
    ring
  · convert! (((slope.const_mul (k ^ 2)).mul (slope.const_sub 1)).mul
      ((slope.const_mul 2).const_sub 1)) using 1
    simp only [Pi.mul_apply]
    ring

/-- The even correction is bounded for every parallel momentum. -/
theorem correction_bound (z : ℝ) : |1 - sqrt 2 * exp (-(z ^ 2) / 2)| ≤ 1 := by
  have lo := exp_pos (-(z ^ 2) / 2)
  have hi := exp_le_one_iff.mpr (show -(z ^ 2) / 2 ≤ 0 by nlinarith only [sq_nonneg z])
  have a : 0 ≤ sqrt 2 := sqrt_nonneg _
  have b : sqrt 2 ≤ 2 := by nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul b hi lo.le (by norm_num : (0 : ℝ) ≤ 2)],
    by linarith only [mul_nonneg a lo.le]⟩

/-- The normalized curvature and third derivative of the logistic give
positive attenuation and strict monotonicity after the even correction. -/
theorem corrected_logistic {g u : ℝ} (hg : 0 < g) (hi : g < 1)
    (small : |u| ≤ 1 / 2) :
    0 < g - u * g * (1 - g) * (1 - 2 * g) ∧
    0 < 1 - u * (1 - 6 * g * (1 - g)) := by
  have h₁ : |1 - 2 * g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |1 - 6 * g * (1 - g)| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [sq_nonneg (g - 1 / 2)], by nlinarith only [mul_pos hg (sub_pos.mpr hi)]⟩
  have prod {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1) : |a * b| ≤ 1 / 2 := by
    rw [abs_mul]
    simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h₃ := prod small h₁
  have h₄ := prod small h₂
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp h₃).2 (mul_pos hg (sub_pos.mpr hi)).le
  constructor
  · nlinarith only [h₅, hg, sq_nonneg g]
  · linarith only [(abs_le.mp h₄).2]

/-- Twice integrating the Gaussian by parts transfers both derivatives
to the canonical cutoff. Integrability of all three products in each
application suffices; Gaussian tails furnish those hypotheses. -/
theorem twice_by_parts (w w₁ w₂ g g₁ g₂ : ℝ → ℝ)
    (dw : ∀ x, HasDerivAt w (w₁ x) x) (ddw : ∀ x, HasDerivAt w₁ (w₂ x) x)
    (dg : ∀ x, HasDerivAt g (g₁ x) x) (ddg : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (i₁ : Integrable (w₁ * g₁)) (i₂ : Integrable (w₂ * g))
    (i₃ : Integrable (w₁ * g)) (i₄ : Integrable (w * g₂)) (i₅ : Integrable (w * g₁)) :
    (∫ x, w₂ x * g x) = ∫ x, w x * g₂ x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => ddw x) (fun x _ => dg x) i₁ i₂ i₃
  have h' := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => dw x) (fun x _ => ddg x) i₄ i₁ i₅
  linarith

/-- The weighted standard Gaussian is exactly the half-variance density. -/
theorem gaussian_tilt (x : ℝ) :
    gaussianPDFReal 0 1 x * (sqrt 2 * exp (-(x ^ 2) / 2)) =
      gaussianPDFReal 0 (1 / 2) x := by
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, sub_zero,
    mul_one]
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 2 * π * (1 / 2) = π by ring, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
  have hn : sqrt (2 : ℝ) ≠ 0 := by positivity
  calc
    _ = (sqrt π)⁻¹ * (exp (-(x ^ 2) / 2) * exp (-(x ^ 2) / 2)) := by field_simp
    _ = _ := by rw [← exp_add]; ring_nf

/-- Second physical moment of a centered Gaussian. -/
theorem gaussian_second (v : NNReal) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

/-- The correction pairs an integrable observable with the difference
of the unit- and half-variance Gaussian measures. -/
theorem weak_difference {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    (∫ x, f x * (1 - sqrt 2 * exp (-(x ^ 2) / 2)) ∂gaussianReal 0 1) =
      (∫ x, f x ∂gaussianReal 0 1) - ∫ x, f x ∂gaussianReal 0 (1 / 2) := by
  have ib := hf.bdd_mul (f := fun x : ℝ => sqrt 2 * exp (-(x ^ 2) / 2)) (by fun_prop)
    (c := 2) (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have le := exp_le_one_iff.mpr (show -(x ^ 2) / 2 ≤ 0 by nlinarith only [sq_nonneg x])
      have hi : sqrt 2 ≤ 2 := by nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
      simpa using mul_le_mul hi le (exp_pos _).le (by norm_num : 0 ≤ (2 : ℝ))))
  have tilt : (∫ x, sqrt 2 * exp (-(x ^ 2) / 2) * f x ∂gaussianReal 0 1) =
      ∫ x, f x ∂gaussianReal 0 (1 / 2) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
      integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : NNReal) ≠ 0)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul]
    rw [← mul_assoc, gaussian_tilt]
  simp_rw [show ∀ x, f x * (1 - sqrt 2 * exp (-(x ^ 2) / 2)) =
    f x - sqrt 2 * exp (-(x ^ 2) / 2) * f x from fun x => by ring]
  rw [integral_sub hf ib, tilt]

/-- The actual bounded correction has zero mass and second moment one half. -/
theorem correction_moments :
    (∫ x, (1 - sqrt 2 * exp (-(x ^ 2) / 2)) ∂gaussianReal 0 1) = 0 ∧
    (∫ x, x ^ 2 * (1 - sqrt 2 * exp (-(x ^ 2) / 2)) ∂gaussianReal 0 1) = 1 / 2 := by
  constructor
  · simpa using weak_difference (f := fun _ => 1) (integrable_const _)
  · have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    rw [weak_difference hsq,
      gaussian_second, gaussian_second]
    norm_num

/-- Ordinary probability translations along the invariant canonical coordinate
commute. Applied to the initial survival function of each species this gives
one hot number-density factor for D, T and electrons. -/
theorem translations_commute (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (f : ℝ → ℝ) (a : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => f (a - p.1 - p.2)) (μ.prod ν)) :
    (∫ x, ∫ y, f (a - x - y) ∂ν ∂μ) = ∫ y, ∫ x, f (a - y - x) ∂μ ∂ν := by
  rw [integral_integral_swap (f := fun x y => f (a - x - y)) hi]
  simp only [sub_right_comm]

/-- Each Gaussian component has trace pressure equal to its normal pressure,
with the two tangential stresses adjusted by opposite amounts. -/
theorem component_stress {pn py pz σ q g₂ : ℝ}
    (y : py - pn = σ ^ 4 / q ^ 2 * g₂)
    (z : pz - pn = -(2 * σ ^ 2 / q ^ 2) * (σ ^ 2 / 2) * g₂) :
    (pn + py + pz) / 3 = pn := by
  linear_combination (y + z) / 3

/-- Widening the front drives the transverse traceless defect uniformly
to zero at fixed asymptotic hot pressure. -/
theorem uniform_anisotropy {p anisotropy L S : ℝ} (hp : 0 ≤ p) (width : 0 < L)
    (factor : 0 < S) {rigidity : ℝ} (hr : 0 ≤ rigidity)
    (room : S * rigidity ≤ L)
    (bound : |anisotropy| ≤ p * rigidity ^ 2 / (4 * L ^ 2)) :
    |anisotropy| ≤ p / (4 * S ^ 2) := by
  have sq := (sq_le_sq₀ (mul_nonneg factor.le hr) width.le).mpr room
  apply bound.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left sq hp]

/-- In the scalar-balanced slab the strength gain is exactly the prescribed
hot pressure drop, and every nonzero angular component on the opposite trace
excludes identification with this fixed direction. -/
theorem collinear_endpoints {b hot μ bOut tail : ℝ} (positive : 0 < b)
    (ph : 0 < hot) (perm : 0 < μ) (ho : 0 ≤ bOut)
    (energy : bOut ^ 2 = b ^ 2 + 2 * μ * hot) (tilted : tail ≠ 0) :
    b < bOut ∧ (bOut, (0 : ℝ)) ≠ (bOut, tail) := by
  exact ⟨by nlinarith only [energy, mul_pos perm ph, positive, ho], by simp [tilted.symm]⟩

end PlasmaLean.Design.TraceThermalEquilibrium
