/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DirichletPressurePedestal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Poloidal field required by a finite-aspect-ratio pressure pedestal

The full horizontal stress identity eliminates the toroidal boundary field.
The manuscript supplies the physical weak-test reduction and maximum principles
for the elliptic comparison functions. This module prices the signed boundary
work, the inboard comparison, the cold-buffer derivative and winding scales.
-/

public section
noncomputable section
namespace PlasmaLean.Design.FiniteTransformOrdering

open MeasureTheory
open scoped Topology

/-- Integrating the boundary traction kills the entire constant toroidal
square. Only the outward part of the horizontal normal can pay for
positive bulk pressure and vertical-field energy. -/
theorem boundary_work {X : Type*} [MeasurableSpace X] (m : Measure X)
    (sqField normal : X → ℝ) {guideSq cap κ μ P Z : ℝ}
    (hn : Integrable normal m) (hp : Integrable (fun x => max (normal x) 0) m)
    (hi : Integrable (fun x => sqField x * normal x) m)
    (sq : ∀ᵐ x ∂m, 0 ≤ sqField x ∧ sqField x ≤ cap)
    (flat : (∫ x, normal x ∂m) = 0) (bend : 0 ≤ κ) (vertical : 0 ≤ Z)
    (stress : (∫ x, sqField x * normal x + guideSq * normal x ∂m) =
      κ * (4 * μ * P + 2 * Z)) :
    κ * (4 * μ * P) ≤ cap * ∫ x, max (normal x) 0 ∂m := by
  rw [integral_add hi (hn.const_mul _), integral_const_mul, flat, mul_zero, add_zero] at stress
  have h₁ : (∫ x, sqField x * normal x ∂m) ≤
      cap * ∫ x, max (normal x) 0 ∂m := by
    rw [← integral_const_mul]
    apply integral_mono_ae hi (hp.const_mul _)
    filter_upwards [sq] with x hx
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hx.1).trans
      (mul_le_mul_of_nonneg_right hx.2 (le_max_right _ _))
  linarith only [stress, h₁, mul_nonneg bend vertical]

/-- Lower and half-disk comparison functions use the same quadratic
supersource. Here \`h=1+κx\` and \`L(r²)=4−2κx/h\`. -/
theorem barrier_laplacian {κ x : ℝ} (hk : 0 ≤ κ) (hκ : κ ≤ 0.01)
    (hx : |x| ≤ 0.90) : 2 ≤ 4 - 2 * κ * x / (1 + κ * x) := by
  have minus := (abs_le.mp hx).1
  have hh : 0 < 1 + κ * x := by
    nlinarith only [mul_le_mul_of_nonneg_left minus hk, hκ]
  have h : 2 * κ * x / (1 + κ * x) ≤ 2 := (div_le_iff₀ hh).mpr (by linarith)
  linarith only [h]

/-- Inboard forcing cannot undo the upper bound on the elliptic source.
This uses monotonicity of the cutoff even for large pressure forcing. -/
theorem inboard_source {L s δ κ x slope : ℝ} (hx : x ≤ 0)
    (metric : 0 ≤ 2 + κ * x) (hδ : 0 ≤ δ) (decreasing : slope ≤ 0)
    (equation : L - s + δ * (2 * x + κ * x ^ 2) * slope = 0) : L ≤ s := by
  have a := mul_nonpos_of_nonpos_of_nonneg hx metric
  have b := mul_nonneg hδ (mul_nonneg_of_nonpos_of_nonpos a decreasing)
  nlinarith only [equation, b]

/-- Evaluation of the inboard comparison at the assured hot point
\`x=−0.70\` bounds the otherwise free constant Dirichlet label. -/
theorem cold_boundary_label {wall hotPoint : ℝ} (hot : hotPoint ≤ 0.253)
    (barrier : -1 + (wall + 1) * (0.70 / 0.90) + (0.70 ^ 2 - 0.90 ^ 2) ≤ hotPoint) :
    wall < 1.03 := by linarith only [hot, barrier]

/-- A one-sided physical value comparison on radial rays gives an
outer derivative bound even if no bound on any interior derivative was
assumed. Only the derivative from the inside is used. -/
theorem normal_from_values (f : ℝ → ℝ) {a C slopeValue : ℝ}
    (derivative : HasDerivWithinAt f slopeValue (Set.Iio a) a)
    (values : ∀ᶠ r in 𝓝[<] a, 0 ≤ f a - f r ∧ f a - f r ≤ C * (a ^ 2 - r ^ 2)) :
    0 ≤ slopeValue ∧ slopeValue ≤ 2 * a * C := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp derivative
  have ht : Filter.Tendsto (fun r : ℝ => C * (a + r)) (𝓝[<] a) (𝓝 (C * (a + a))) :=
    (continuous_const.mul (continuous_const.add continuous_id)).continuousWithinAt
  constructor
  · apply ge_of_tendsto hs
    filter_upwards [values, self_mem_nhdsWithin] with r h hr
    rw [slope_def_field]
    apply (le_div_iff_of_neg (sub_neg.mpr hr)).mpr
    linarith only [h.1]
  · rw [show 2 * a * C = C * (a + a) by ring]
    apply le_of_tendsto_of_tendsto hs ht
    filter_upwards [values, self_mem_nhdsWithin] with r h hr
    rw [slope_def_field]
    apply (div_le_iff_of_neg (sub_neg.mpr hr)).mpr
    nlinarith only [h.2]

/-- The radial upper barrier on the source-free annulus gives an outer
normal derivative below 7.5 in dimensionless flux-label units. -/
theorem cold_normal {wall slope : ℝ} (upper : wall < 1.03)
    (comparison : slope ≤ 2 * 0.90 * wall / (0.90 ^ 2 - 0.75 ^ 2)) :
    slope < 7.5 := by
  norm_num at comparison
  linarith only [upper, comparison]

/-- With the nominal pressures, a hot disk of radius 0.70 and outer
radius 0.90 force a hoop-weighted squared poloidal field above 2.06κ. -/
theorem nominal_boundary {κ μ drop peakSq : ℝ} (hk : 0 < κ)
    (mu : 1.256e-6 ≤ μ) (pressure : 480652 ≤ drop)
    (virial : κ * (4 * μ * (Real.pi * 0.70 ^ 2 * drop)) ≤ (2 * 0.90) * peakSq) :
    2.06 * κ < peakSq := by
  have p : 3.14 * 0.70 ^ 2 * 480652 ≤ Real.pi * 0.70 ^ 2 * drop :=
    mul_le_mul (by nlinarith only [Real.pi_gt_d2.le]) pressure (by norm_num) (by positivity)
  have cost := mul_le_mul mu p (by norm_num) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left cost hk.le, virial, hk]

/-- Any N-305 solution in the calibrated source family, including solutions
outside the perturbative construction, must have k² > 0.19² κ. -/
theorem pitch_floor {κ k peakSq : ℝ} (hk : 0 < κ)
    (hoop : 2.06 * κ < peakSq) (buffer : peakSq ≤ (7.5 * k) ^ 2) :
    0.19 ^ 2 * κ < k ^ 2 := by
  have strict := mul_pos (by norm_num : 0 < (2.06 : ℝ) - 7.5 ^ 2 * 0.19 ^ 2) hk
  linarith only [hoop, buffer, strict]

/-- A regular marked loop with normalized gradient floor and perimeter
cap converts the actual travel time into a lower full-turn transform. -/
theorem collar_winding {κ k travel rotation : ℝ} (hk : 0 < κ) (pitch : 0 < k)
    (hT : 0 < travel) (time : travel ≤ (κ / k) * (4 * 5.2 / (0.99 * 0.40)))
    (turn : rotation * travel = 2 * Real.pi) : 0.119 * k < rotation * κ := by
  have hi : 0 < rotation := (mul_pos_iff_of_pos_right hT).mp (by rw [turn]; positivity)
  have ht : travel * k ≤ κ * (4 * 5.2 / (0.99 * 0.40)) := by
    calc
      _ ≤ (κ / k * (4 * 5.2 / (0.99 * 0.40))) * k :=
        mul_le_mul_of_nonneg_right time pitch.le
      _ = _ := by field_simp
  have bound := mul_le_mul_of_nonneg_left ht hi.le
  rw [← mul_assoc, turn] at bound
  nlinarith only [bound, mul_le_mul_of_nonneg_right Real.pi_gt_d2.le pitch.le, pitch]

/-- The N-265 repeat floor already puts the regular fitted marks above
130000 lifted turns. A rotation upper bound of one is incompatible. -/
theorem nominal_turns {κ k rotation : ℝ} (hk : 0 < κ) (pitch : 0 < k)
    (repeatFloor : κ ≤ 1 / (2 : ℝ) ^ 45)
    (field : 0.19 ^ 2 * κ < k ^ 2) (wind : 0.119 * k < rotation * κ) :
    130000 < rotation := by
  have bound : 1100000 * κ < k := by
    by_contra! h
    have hsq := pow_le_pow_left₀ pitch.le h 2
    have hκ := mul_le_mul_of_nonneg_right repeatFloor hk.le
    norm_num at hκ
    nlinarith only [hsq, field, hκ, hk]
  by_contra! h
  nlinarith only [mul_le_mul_of_nonneg_right h hk.le, bound, wind, hk]

/-- For many regular leaves, the total width of labels with a finite
upper winding target is priced by the coarea integral of the travel times.
Here the measure is restricted to those selected labels. -/
theorem finite_winding_width {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (travel : X → ℝ) {κ k J area : ℝ}
    (bend : 0 < κ) (pitch : 0 < k) (cap : 0 < J) (hi : Integrable travel m)
    (selected : ∀ᵐ u ∂m, 2 * Real.pi * k / (J * κ) ≤ travel u)
    (coarea : (∫ u, travel u ∂m) ≤ area) :
    m.real Set.univ ≤ J * κ * area / (2 * Real.pi * k) := by
  have h := (integral_mono_ae (integrable_const _) hi selected).trans coarea
  rw [integral_const, smul_eq_mul] at h
  apply (le_div_iff₀ (by positivity)).mpr
  have he : m.real Set.univ * (2 * Real.pi * k / (J * κ)) =
      (m.real Set.univ * (2 * Real.pi * k)) / (J * κ) := by ring
  rw [he] at h
  linarith only [(div_le_iff₀ (mul_pos cap bend)).mp h]

end PlasmaLean.Design.FiniteTransformOrdering
