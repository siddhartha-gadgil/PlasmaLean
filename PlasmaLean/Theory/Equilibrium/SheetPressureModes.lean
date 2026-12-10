/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Uniform pressure error on a magnetic interface

A core field `c H` and a vacuum shell field `a H + b K` produce a squared
strength jump in the span of `|H|², H·K, |K|²`. A full rank matrix of
nonconstant trace moments bounds the best uniform fit to a constant jump.
The bound applies to all coefficients, including unbounded magnetic periods.
-/
public section
noncomputable section
namespace PlasmaLean.Equilibrium.SheetPressureModes

open Matrix MeasureTheory
open scoped Matrix

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- Integrate the mismatch against a bounded weight on normalized angle space.
The constant weight gives the mean and a zero-mean cosine gives a Fourier row. -/
theorem trace_moment_bound (ν : Measure X) [IsProbabilityMeasure ν]
    (S : ι → X → ℝ) (d : ι → ℝ) (w : X → ℝ) (P e k : ℝ)
    (hw : Integrable w ν) (hS : ∀ j, Integrable (fun x => w x * S j x) ν)
    (hweight : ∀ᵐ x ∂ν, |w x| ≤ k)
    (hfit : ∀ᵐ x ∂ν, |P - ∑ j, d j * S j x| ≤ e) :
    |P * (∫ x, w x ∂ν) - ∑ j, d j * ∫ x, w x * S j x ∂ν| ≤ k * e := by
  let f := fun x => w x * (P - ∑ j, d j * S j x)
  have hbound : ∀ᵐ x ∂ν, ‖f x‖ ≤ k * e := by
    filter_upwards [hweight, hfit] with x hx hy
    simpa only [f, Real.norm_eq_abs, abs_mul] using
      mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hfun : f = fun x => P * w x - ∑ j, d j * (w x * S j x) := by
    funext x
    simp only [f, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hterms : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun x => d j * (w x * S j x)) ν := fun j _ => (hS j).const_mul _
  have h := norm_integral_le_of_norm_le_const hbound
  rw [hfun, integral_sub (hw.const_mul P) (integrable_finsetSum _ hterms),
    integral_finsetSum _ hterms, integral_const_mul] at h
  simpa only [Real.norm_eq_abs, integral_const_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, mul_one] using h

/-- Express the mean row in the measured mode rows by solving the dual
system. The resulting estimate is independent of the fitted coefficients. -/
theorem uniform_mismatch [DecidableEq ι] (M : Matrix ι ι ℝ) (m d : ι → ℝ)
    {P e : ℝ} (hdet : IsUnit M.det) (hmean : |P - m ⬝ᵥ d| ≤ e)
    (hmodes : ∀ i, |(M *ᵥ d) i| ≤ 2 * e) :
    |P| ≤ (1 + 2 * ∑ i, |(m ᵥ* M⁻¹) i|) * e := by
  let weights := m ᵥ* M⁻¹
  have hdual : weights ᵥ* M = m := by simp [weights, M.nonsing_inv_mul hdet]
  have hrow : m ⬝ᵥ d = weights ⬝ᵥ (M *ᵥ d) := by rw [dotProduct_mulVec, hdual]
  have hsum : |m ⬝ᵥ d| ≤ (∑ i, |weights i|) * (2 * e) := by
    rw [hrow, dotProduct, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmodes i) (abs_nonneg _)
  calc
    |P| = |(P - m ⬝ᵥ d) + m ⬝ᵥ d| := by rw [sub_add_cancel]
    _ ≤ |P - m ⬝ᵥ d| + |m ⬝ᵥ d| := abs_add_le _ _
    _ ≤ e + (∑ i, |weights i|) * (2 * e) := add_le_add hmean hsum
    _ = _ := by dsimp [weights]; ring

/-- The full test from angle-space data. Any bounded mean-zero mode may
replace the usual twice-cosine. Only products that actually occur in the
trace measurements need be integrable. -/
theorem uniform_trace_mismatch [DecidableEq ι] (ν : Measure X) [IsProbabilityMeasure ν]
    (S w : ι → X → ℝ) (d : ι → ℝ) (P e : ℝ)
    (hS : ∀ j, Integrable (S j) ν) (hw : ∀ i, Integrable (w i) ν)
    (hprod : ∀ i j, Integrable (fun x => w i x * S j x) ν)
    (hzero : ∀ i, ∫ x, w i x ∂ν = 0) (hamp : ∀ i, ∀ᵐ x ∂ν, |w i x| ≤ 2)
    (hfit : ∀ᵐ x ∂ν, |P - ∑ j, d j * S j x| ≤ e)
    (M : Matrix ι ι ℝ) (hM : ∀ i j, M i j = ∫ x, w i x * S j x ∂ν)
    (hdet : IsUnit M.det) :
    |P| ≤ (1 + 2 * ∑ i, |((fun j => ∫ x, S j x ∂ν) ᵥ* M⁻¹) i|) * e := by
  apply uniform_mismatch M _ d hdet
  · have h := trace_moment_bound ν S d (fun _ => 1) P e 1 (integrable_const _)
        (fun j => by simpa using hS j) (by simp) hfit
    simpa [dotProduct, mul_comm] using h
  · intro i
    have h := trace_moment_bound ν S d (w i) P e 2 (hw i) (hprod i) (hamp i) hfit
    simpa [mulVec, dotProduct, hM, hzero, mul_comm] using h

/-- The normalized inverse has bounded size if the first-variation matrix
is nonsingular. This form remains informative as the wall amplitude tends to zero. -/
theorem scaled_mismatch {P e ε L K : ℝ} (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hbound : |P| ≤ (1 + 2 * L) * e) (hdual : ε * L ≤ K) :
    ε * |P| ≤ (ε + 2 * K) * e := by
  calc
    ε * |P| ≤ ε * ((1 + 2 * L) * e) := mul_le_mul_of_nonneg_left hbound hε
    _ = (ε + 2 * (ε * L)) * e := by ring
    _ ≤ _ := by gcongr

/-- A proportional shell field attains a matching upper order whenever the
guide's squared strength is within a relative tolerance of its reference. -/
theorem proportional_trial {S S₀ δ : ℝ} (P : ℝ) (hS₀ : 0 < S₀)
    (hS : |S - S₀| ≤ δ * S₀) : |P - (P / S₀) * S| ≤ |P| * δ := by
  have hid : P - (P / S₀) * S = -(P / S₀ * (S - S₀)) := by
    field_simp
    ring
  rw [hid, abs_neg, abs_mul, abs_div, abs_of_pos hS₀]
  calc
    _ ≤ (|P| / S₀) * (δ * S₀) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by field_simp

end PlasmaLean.Equilibrium.SheetPressureModes
