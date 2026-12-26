/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Constant-pressure kinetic profiles from three velocity scales

Sample an isotropic middle distribution at its own speed and at two rescaled
speeds. A signed combination reproduces evaluation at zero on all polynomials
of total degree at most five. Weight it by the squared full-orbit gyrocentre
radius, then add the original middle distribution. The resulting population
is nonnegative and changes only density among velocity moments through degree
three. The underlying reference is a straight cylinder in a uniform guide field.
-/

public section
noncomputable section
namespace PlasmaLean.Kinetic.GyrocentreProfile

open Polynomial MeasureTheory

/-- Sampling both signs of a velocity is measure preserving for an even prototype. -/
def pair (p : ℝ[X]) (z : ℝ) : ℝ := (p.eval z + p.eval (-z)) / 2

/-- The signed combination of low, middle and high velocity scales. -/
def mixture (low middle high : ℝ) : ℝ :=
  2000000 / (999 * 1999) * low - 2 / 999 * middle + 1 / 1999 * high

private theorem pair_eq {p : ℝ[X]} (hp : p.natDegree ≤ 5) (z : ℝ) :
    pair p z = p.coeff 0 + p.coeff 2 * z ^ 2 + p.coeff 4 * z ^ 4 := by
  have hd : p.natDegree < 6 := by omega
  simp only [pair, eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The signed three-scale spectrum has mass one and cancels all higher
directional polynomial moments through degree five. This also applies to each
ray of a smooth rotationally invariant velocity distribution. -/
theorem reproduces_zero {p : ℝ[X]} (hp : p.natDegree ≤ 5) {lo hi : ℝ}
    (hlo : lo ^ 2 = 1 / 1000) (hhi : hi ^ 2 = 2) :
    mixture (pair p lo) (pair p 1) (pair p hi) = p.eval 0 := by
  have l4 : lo ^ 4 = (1 / 1000 : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, hlo]
  have h4 : hi ^ 4 = (2 : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, hhi]
  rw [pair_eq hp, pair_eq hp, pair_eq hp, l4, h4, hlo, hhi, ← coeff_zero_eq_eval_zero]
  unfold mixture
  ring

/-- Multiply any moment through degree three by a squared gyrocentre radius,
which is quadratic down each fixed velocity ray. Only the zero-velocity values
survive the signed combination. This includes every stress and heat-flux component. -/
theorem quadratic_weight {weight obs : ℝ[X]} (hw : weight.natDegree ≤ 2)
    (ho : obs.natDegree ≤ 3) {lo hi : ℝ} (hlo : lo ^ 2 = 1 / 1000) (hhi : hi ^ 2 = 2) :
    mixture (pair (weight * obs) lo) (pair (weight * obs) 1)
      (pair (weight * obs) hi) = weight.eval 0 * obs.eval 0 := by
  rw [← eval_mul]
  apply reproduces_zero _ hlo hhi
  exact (natDegree_mul_le ..).trans (by omega)

/-- Integrate the ray identity against the actual normalized prototype. With
strength 99 and dimensionless weight at zero equal to r²/a², the constant
observable acquires 99 r²/a², while every positive-degree homogeneous moment
through degree three keeps its middle-prototype value. -/
theorem integrated_moment {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (weight obs : X → ℝ[X]) {lo hi strength W O : ℝ}
    (hlo : lo ^ 2 = 1 / 1000) (hhi : hi ^ 2 = 2)
    (hw : ∀ z, (weight z).natDegree ≤ 2) (ho : ∀ z, (obs z).natDegree ≤ 3)
    (w0 : ∀ z, (weight z).eval 0 = W) (o0 : ∀ z, (obs z).eval 0 = O)
    (hm : Integrable (fun z => pair (obs z) 1) ν) :
    (∫ z, pair (obs z) 1 + strength * mixture (pair (weight z * obs z) lo)
      (pair (weight z * obs z) 1) (pair (weight z * obs z) hi) ∂ν) =
        (∫ z, pair (obs z) 1 ∂ν) + strength * (W * O) := by
  simp_rw [fun z => quadratic_weight (hw z) (ho z) hlo hhi, w0, o0]
  rw [integral_add hm (integrable_const _)]
  simp

/-- The negative part is supported on the middle prototype. There the ratio
of squared gyrocentre radius to vessel radius squared is at most four. -/
theorem population_nonneg {low middle high w : ℝ} (hl : 0 ≤ low) (hm : 0 ≤ middle)
    (hh : 0 ≤ high) (hw : 0 ≤ w) (hs : middle ≠ 0 → w ≤ 4) :
    0 ≤ middle + 99 * w * mixture low middle high := by
  unfold mixture
  by_cases h : middle = 0
  · rw [h]
    nlinarith only [mul_nonneg hw hl, mul_nonneg hw hh]
  · have hwm := mul_le_mul_of_nonneg_right (hs h) hm
    nlinarith only [hwm, hm, mul_nonneg hw hl, mul_nonneg hw hh]

/-- A factor one hundred in density at constant scalar pressure gives a factor
one hundred between the centre and edge pressure temperatures. -/
theorem edge_temperature {n θ : ℝ} (hn : 0 < n) : n * θ / (n * (1 + 99)) = θ / 100 := by
  field_simp [hn.ne']
  ring

end PlasmaLean.Kinetic.GyrocentreProfile
