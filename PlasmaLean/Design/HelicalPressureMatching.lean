/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import PlasmaLean.Theory.Equilibrium.ClosedSurfaceStrength
import Mathlib.Tactic

/-! # Rotation of a harmonic field on a retained magnetic torus

`d` is the coefficient of the meridional harmonic form. In the physical
toroidal angle the relative lifted phase satisfies `F' = d * K`, with `K`
strictly positive. Its long-time slope is the difference of real rotational
transforms. The accompanying note establishes this geometry on a fixed gap.
-/

public section
namespace PlasmaLean.Design.HelicalPressureMatching

open Filter Set
open scoped Topology

/-- Evaluating a covector on a linear combination eliminates the part of
the guide which it annihilates. All four components use the same chart. -/
theorem transverse_component {a b h₁ h₂ g₁ g₂ c d : ℝ}
    (annihilates : a * h₁ + b * h₂ = 0) :
    a * (c * h₁ + d * g₁) + b * (c * h₂ + d * g₂) = d * (a * g₁ + b * g₂) := by
  linear_combination c * annihilates

/-- The exact difference between the section-clock pitches of two harmonic
period choices has the sign of a single oriented tangent determinant. -/
theorem ordered_pitches {hθ hs gθ gs d e : ℝ}
    (periods : d < e) (clock₁ : 0 < hs + d * gs) (clock₂ : 0 < hs + e * gs)
    (orientation : 0 < gθ * hs - hθ * gs) :
    (hθ + d * gθ) / (hs + d * gs) < (hθ + e * gθ) / (hs + e * gs) := by
  apply (div_lt_div_iff₀ clock₁ clock₂).mpr
  nlinarith only [mul_pos (sub_pos.mpr periods) orientation]

/-- In coordinates conjugating the lower return to a rigid rotation, a
strict positive lift gap accumulates on every iterate of the upper map. -/
theorem accumulated_lift_gap (P : ℝ → ℝ) {base gap : ℝ}
    (opening : ∀ x, x + base + gap ≤ P x) (x : ℝ) (n : ℕ) :
    x + n * (base + gap) ≤ P^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    push_cast
    linarith only [ih, opening (P^[n] x)]

/-- A mean-value point on an actual finite run gives a signed lower bound,
valid for either sign of the circulation. -/
theorem finite_clock_cost (F K : ℝ → ℝ) {d k T : ℝ} (pos : 0 < T)
    (der : ∀ x ≥ 0, HasDerivAt F (d * K x) x) (opening : ∀ x > 0, k ≤ K x) :
    d ^ 2 * k ≤ d * ((F T - F 0) / T) := by
  obtain ⟨x, hx, sample⟩ := exists_hasDerivAt_eq_slope F (fun x => d * K x) pos
    (fun y hy => (der y hy.1).continuousAt.continuousWithinAt) (fun y hy => der y hy.1.le)
  rw [sub_zero] at sample
  rw [← sample]
  nlinarith only [mul_le_mul_of_nonneg_left (opening x hx.1) (sq_nonneg d)]

/-- Asymptotic physical winding retains the signed cost of the finite
turns, even when the comparison field is not smoothly linearizable. -/
theorem rotation_current_cost (F K : ℝ → ℝ) {d k drift : ℝ}
    (der : ∀ x ≥ 0, HasDerivAt F (d * K x) x) (opening : ∀ x > 0, k ≤ K x)
    (wind : Tendsto (fun T => (F T - F 0) / T) atTop (𝓝 drift)) :
    d ^ 2 * k ≤ d * drift := by
  apply ge_of_tendsto (wind.const_mul d)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact finite_clock_cost F K hT der opening

/-- A lifted transform tolerance bounds the meridional period coefficient
times the transverse opening. No value of the longitudinal period is fixed. -/
theorem period_tolerance {d k drift tol : ℝ} (cost : d ^ 2 * k ≤ d * drift)
    (error : |drift| ≤ tol) : |d| * k ≤ tol := by
  by_cases zero : d = 0
  · simpa only [zero, abs_zero, zero_mul] using (abs_nonneg drift).trans error
  have h : d ^ 2 * k ≤ |d| * tol := calc
    _ ≤ d * drift := cost
    _ ≤ |d * drift| := le_abs_self _
    _ = |d| * |drift| := abs_mul _ _
    _ ≤ |d| * tol := mul_le_mul_of_nonneg_left error (abs_nonneg d)
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr zero)).mp
  simpa only [← mul_assoc, ← sq, sq_abs] using h

/-- Bound the period error relative to the free longitudinal amplitude by
eliminating the unknown maximum section speed of the measured field. -/
theorem relative_period_tolerance {d c N opening tol speed h g : ℝ}
    (nonnegative : 0 ≤ tol) (comparison : |d| * (N * opening) ≤ tol * speed)
    (clock : speed ≤ |c| * h + |d| * g) (den : 0 < N * opening - tol * g) :
    |d| ≤ (tol * |c| * h) / (N * opening - tol * g) := by
  apply (le_div_iff₀ den).mpr
  nlinarith only [comparison, mul_le_mul_of_nonneg_left clock nonnegative]

/-- Recovering the exact original transform on the very same marked set
recovers its harmonic period ray. -/
theorem matched_period_zero {d k : ℝ} (opening : 0 < k) (cost : d ^ 2 * k ≤ d * 0) :
    d = 0 := by
  by_contra h
  have pos := mul_pos (sq_pos_of_ne_zero h) opening
  linarith only [cost, pos]

/-- A continuous family admitting the signed cost at its two endpoint
circulations realizes every enclosed winding, including rational targets. -/
theorem realizes_nearby_rotations (rotation : ℝ → ℝ) {D k base target : ℝ}
    (width : 0 < D) (hc : ContinuousOn rotation (Icc (-D) D))
    (lo : (-D) ^ 2 * k ≤ (-D) * (rotation (-D) - base))
    (hi : D ^ 2 * k ≤ D * (rotation D - base))
    (targetRange : target ∈ Icc (base - D * k) (base + D * k)) :
    ∃ d ∈ Icc (-D) D, rotation d = target := by
  have h₁ : D * k ≤ base - rotation (-D) := by
    apply (mul_le_mul_iff_right₀ width).mp
    linarith only [lo]
  have h₂ : D * k ≤ rotation D - base := by
    apply (mul_le_mul_iff_right₀ width).mp
    linarith only [hi]
  apply intermediate_value_Icc (by linarith only [width]) hc
  constructor
  · linarith only [h₁, targetRange.1]
  · linarith only [h₂, targetRange.2]

/-- If the field on each side of a free sheet is a scalar multiple of the
same guide, the two strength samples determine the full pressure jump. -/
theorem mobile_sheet_pressure {inner outer m M μ Δp : ℝ} (gap : m < M) (permeability : 0 < μ)
    (atMin : (outer ^ 2 - inner ^ 2) * m = 2 * μ * Δp)
    (atMax : (outer ^ 2 - inner ^ 2) * M = 2 * μ * Δp) :
    outer ^ 2 = inner ^ 2 ∧ Δp = 0 := by
  have product : (outer ^ 2 - inner ^ 2) * (M - m) = 0 := by
    linear_combination atMax - atMin
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (ne_of_gt (sub_pos.mpr gap)))
  rw [eq, sub_self, zero_mul] at atMin
  exact ⟨eq, (mul_eq_zero.mp atMin.symm).resolve_left (ne_of_gt (by positivity))⟩

end PlasmaLean.Design.HelicalPressureMatching
