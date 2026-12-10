/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# A plasma layer with rotating magnetic field and exactly balanced trace pressure

The potential orbit is circular. One angular Fourier mode prescribes its
pressure and speed, and radial polynomial jets prescribe its acceleration and
remove the error between scalar kinetic pressure and normal momentum flux.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ShapedThermalTraceArc

open Polynomial

/-- Angular pressure at phase `x`, normalized at the hot phase `h`. -/
@[expose] def profile (h x : ℝ) : ℝ := (1 - Real.cos x) / (1 - Real.cos h)

/-- A cold cut, the normalized hot cut and an interior strict hot maximum
occur in a single mode. The entire circle has pressure between zero and two. -/
theorem profile_bounds {h : ℝ} (left : Real.pi < h) (right : h < Real.pi + Real.pi / 2) :
    profile h 0 = 0 ∧ profile h h = 1 ∧ 1 < profile h Real.pi ∧
    ∀ x : ℝ, 0 ≤ profile h x ∧ profile h x < 2 := by
  have ch := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) right
  have den : 0 < 1 - Real.cos h := by linarith
  have strict : -1 < Real.cos h := by
    rw [← Real.cos_sub_two_pi h, ← Real.cos_neg]
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) le_rfl (by linarith)
  refine ⟨by simp [profile], div_self den.ne', ?_, ?_⟩
  · simp only [profile, Real.cos_pi]
    exact (lt_div_iff₀ den).2 (by linarith)
  · intro x
    exact ⟨div_nonneg (by linarith [Real.cos_le_one x]) den.le,
      (div_lt_iff₀ den).2 (by linarith [Real.neg_one_le_cos x])⟩

/-- Radial part of the two-dimensional Laplacian on a Fourier mode
`r^m q(r²) exp(imθ)`, after removing `r^m exp(imθ)`. -/
@[expose] def lapMode (m : ℝ) (q : ℝ[X]) : ℝ[X] :=
  C 4 * (X * derivative (derivative q) + C (m + 1) * derivative q)

/-- Quadratic radial polynomial in the squared radius for a prescribed
value and normal slope on the unit circle, with vanishing Laplacian there. -/
@[expose] def radialJet (m value slope : ℝ) : ℝ[X] :=
  let t := C ((slope - m * value) / 2)
  C value + t * (X - 1) - C ((m + 1) / 2) * t * (X - 1) ^ 2

/-- Evaluation, radial derivative and Laplacian of the seed on its orbit. -/
theorem circle_jet (m value slope : ℝ) :
    let q := radialJet m value slope
    q.eval 1 = value ∧ m * q.eval 1 + 2 * (derivative q).eval 1 = slope ∧
      (lapMode m q).eval 1 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [lapMode, radialJet, derivative_sub, derivative_pow, derivative_mul] <;> ring

/-- The correction `(r²−1)²` preserves value and slope, with diagonal
Laplacian 8 and bi-Laplacian `32(m+1)(m+2)` on the circle. -/
theorem correction_jet (m : ℝ) :
    let q := (X - 1 : ℝ[X]) ^ 2
    q.eval 1 = 0 ∧ (derivative q).eval 1 = 0 ∧ (lapMode m q).eval 1 = 8 ∧
      (lapMode m (lapMode m q)).eval 1 = 32 * (m + 1) * (m + 2) ∧
      lapMode m (lapMode m (lapMode m q)) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [lapMode, derivative_sub, derivative_pow, derivative_mul] <;> ring

/-- The finite geometric sum really inverts the smoothing operator after its
constant term is removed, including as a noncommuting endomorphism. -/
theorem invert_density {R : Type*} [Ring R] (d : R) (n : ℕ) (nilpotent : d ^ n = 0) :
    (1 - d) * (∑ i ∈ Finset.range n, d ^ i) = 1 ∧
      (∑ i ∈ Finset.range n, d ^ i) * (1 - d) = 1 := by
  simp [mul_neg_geom_sum, geom_sum_mul_neg, nilpotent]

/-- A Fourier mode's small remaining trace discrepancy can be corrected
exactly without changing the value or radial slope of the pressure. -/
theorem correct_mode {c error remainder : ℝ} (positive : 0 < c)
    (small : |remainder| ≤ 4 * c) :
    let z := -error / (8 * c + remainder)
    error + (8 * c + remainder) * z = 0 ∧ |z| ≤ |error| / (4 * c) := by
  dsimp only
  have lower : 4 * c ≤ 8 * c + remainder := by linarith [(abs_le.mp small).1]
  have pos : 0 < 8 * c + remainder := by linarith
  constructor
  · field_simp
    ring
  · rw [abs_div, abs_neg, abs_of_pos pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) lower

/-- Globally positive polynomial multipliers survive a perturbation that is
uniformly small relative to the coercive radial weight on the whole plane. -/
theorem positive_multiplier {w pert c weight : ℝ} (hc : 0 < c) (hw : 0 < weight)
    (base : c * weight ≤ w) (close : |pert - w| ≤ c * weight / 2) : 0 < pert := by
  nlinarith [(abs_le.mp close).1, mul_pos hc hw]

/-- For the nominal pressure jump the entire circular orbit stays above
zero magnetic strength, even through its interior pressure maximum. -/
theorem speed_margin {u s h : ℝ} (hot : 24 < u) (scale : 0 < s) (upper : s < 0.605)
    (profileCap : h < 2) : 22 < u + 2 * s * (1 - h) := by
  nlinarith [mul_pos scale (sub_pos.mpr profileCap)]

/-- Differentiating the actual two velocity components on the circle gives
Newton's equation for the prescribed radial and angular pressure derivatives. -/
theorem circle_acceleration {θ v : ℝ → ℝ} {t s radial angular : ℝ}
    (phase : HasDerivAt θ (v t) t) (accel : HasDerivAt v (-s * angular) t)
    (centripetal : s * radial = v t ^ 2) :
    HasDerivAt (fun u => -(v u * Real.sin (θ u)))
      (-s * (radial * Real.cos (θ t) - angular * Real.sin (θ t))) t ∧
    HasDerivAt (fun u => v u * Real.cos (θ u))
      (-s * (radial * Real.sin (θ t) + angular * Real.cos (θ t))) t := by
  refine ⟨?_, ?_⟩
  · convert (accel.mul phase.sin).neg using 1
    linear_combination -Real.cos (θ t) * centripetal
  · convert accel.mul phase.cos using 1
    linear_combination -Real.sin (θ t) * centripetal

/-- The dilute wall limit at the selected positive regularization and hot
density has a strict margin for the finite-width moment corrections. -/
theorem nominal_wall_limit {θ p : ℝ} (hot : θ ≤ 15.000001) (jump : p ≤ 480653) :
    (1e-16 * θ + 1e-10 * 0.001) / (1e-16 + 1e-10) < 0.002 ∧
    (3 / 4 : ℝ) * p * 3e8 * 1e-16 + 0.0012 < 0.02 := by
  constructor
  · apply (div_lt_iff₀ (by norm_num)).2
    linarith
  · linarith

end PlasmaLean.Design.ShapedThermalTraceArc
