/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-!
# Finite-pulse reaction diagnostic from the populated velocity windows

Choose two velocity windows on which the microscopic D–T kernel σ(v_rel)v_rel
has a positive lower bound. A hot tag close in phase-space L¹ to a homogeneous
reference supplies lower bounds on both local window densities in spatial L¹.
Their product need not converge in L¹, but one can bound its integral from below.
Applying this diagnostic to a collisionless solution gives a test reaction rate.
Fuel depletion, product births and deposited energy require a reacting model.
-/

public section
namespace PlasmaLean.Design.ShapedWallReaction

open MeasureTheory Set

/-- Only deficits of either nonnegative fuel population can lower the pair count.
The product of upward fluctuations never needs an upper bound. -/
theorem pair_floor {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b - b * |x - a| - a * |y - b| ≤ x * y := by
  rcases le_total x a with h | h <;> rcases le_total y b with k | k
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr k)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr k)]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr k), mul_nonneg ha (sub_nonneg.mpr k)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr k)]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr h), mul_nonneg hb (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr k)]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr h), mul_nonneg ha (sub_nonneg.mpr k),
      mul_nonneg hb (sub_nonneg.mpr h)]

/-- Integrate against physical volume on the declared region. The kinetic input
is domination of the actual microscopic rate by the two populated windows in
the indicated direction, and the two errors are in particle counts. -/
theorem window_rate_floor {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (D T rate : X → ℝ) {a b kernel errD errT : ℝ}
    (hD : ∀ᵐ x ∂ν, 0 ≤ D x) (hT : ∀ᵐ x ∂ν, 0 ≤ T x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ kernel) (bound : ∀ᵐ x ∂ν, kernel * (D x * T x) ≤ rate x)
    (ir : Integrable rate ν) (id : Integrable (fun x => |D x - a|) ν)
    (it : Integrable (fun x => |T x - b|) ν)
    (ed : (∫ x, |D x - a| ∂ν) ≤ errD) (et : (∫ x, |T x - b| ∂ν) ≤ errT) :
    kernel * (ν.real univ * (a * b) - b * errD - a * errT) ≤ ∫ x, rate x ∂ν := by
  have hd := id.const_mul b
  have ht := it.const_mul a
  have h₀ : Integrable (fun _ : X => a * b) ν := integrable_const _
  have hfirst : Integrable (fun x => a * b - b * |D x - a|) ν := h₀.sub hd
  have h := integral_mono_ae ((hfirst.sub ht).const_mul kernel) ir
    ((hD.and (hT.and bound)).mono fun x hx =>
      (mul_le_mul_of_nonneg_left (pair_floor hx.1 hx.2.1 ha hb) hk).trans hx.2.2)
  simp only [Pi.sub_apply, integral_const_mul] at h
  rw [integral_sub hfirst ht, integral_sub h₀ hd,
    integral_const, smul_eq_mul] at h
  simp only [integral_const_mul] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [mul_le_mul_of_nonneg_left ed hb, mul_le_mul_of_nonneg_left et ha]

end PlasmaLean.Design.ShapedWallReaction
