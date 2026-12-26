/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Cardinality

/-! # Curvature invariants and tangent-axis distributions on the material wall

N-372 uses the two scalar invariants `K` and `|∇K|²`. This module checks
the finite packet frequency selection, the three contributions to its cubic
coefficient, the obstruction to preserving independent invariants, and the
local grazing transport equations. The geometric and ODE arguments are in
the accompanying note.
-/

public section

namespace PlasmaLean.Design.IntrinsicWallKilling

/-- To reach first frequency six in a product of three actual packet modes,
all three must have first frequency two. Their second frequencies are then
negative even integers; here `nᵢ` denotes half their absolute value. -/
theorem packet_triple {j₁ j₂ j₃ n₁ n₂ n₃ : ℤ}
    (jmax₁ : j₁ ≤ 2) (jmax₂ : j₂ ≤ 2) (jmax₃ : j₃ ≤ 2)
    (jsum : j₁ + j₂ + j₃ = 6)
    (nmax₁ : n₁ ≤ 13) (nmax₂ : n₂ ≤ 13) (nmax₃ : n₃ ≤ 13)
    (nsum : n₁ + n₂ + n₃ = 38) :
    (j₁ = 2 ∧ j₂ = 2 ∧ j₃ = 2) ∧
      ((n₁ = 12 ∧ n₂ = 13 ∧ n₃ = 13) ∨
       (n₁ = 13 ∧ n₂ = 12 ∧ n₃ = 13) ∨
       (n₁ = 13 ∧ n₂ = 13 ∧ n₃ = 12)) := by omega

/-- In `dF ∧ d|∇F|²` the ordered frequency triple `(i,j,k)` has multiplier
`det(i,j+k) dot(j,k)` in one-cell flat coordinates. -/
def wedgeMultiplier (ix iy jx jy kx ky : ℤ) : ℤ :=
  (ix * (jy + ky) - iy * (jx + kx)) * (jx * kx + jy * ky)

/-- Both permutations with derivative frequency `(2,−26)` contribute. -/
theorem packet_wedge_multiplier :
    wedgeMultiplier 2 (-24) 2 (-26) 2 (-26) +
      wedgeMultiplier 2 (-26) 2 (-24) 2 (-26) +
      wedgeMultiplier 2 (-26) 2 (-26) 2 (-24) = -416 := by
  norm_num [wedgeMultiplier]

/-- The two real Fourier coefficients, bounded independently using the
packet's 384-bit interval routine, give a positive coefficient even with
the displayed coarse integer bounds. -/
theorem packet_wedge_lower {a b : ℝ} (ha : 9000000000 < a)
    (hb : b < -24000000000) :
    800000000000000000000000000000000 < -416 * a ^ 2 * b := by
  have aa : (9000000000 : ℝ) ^ 2 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a + 9000000000 by linarith)]
  have h := mul_lt_mul_of_pos_left (show (24000000000 : ℝ) < -b by linarith)
    (show 0 < a ^ 2 by positivity)
  linarith

/-- No vector other than zero annihilates two independent covectors.
The two covectors here are the differentials of intrinsic scalar invariants. -/
theorem invariant_direction_zero {kx ky sx sy vx vy : ℝ}
    (independent : kx * sy - ky * sx ≠ 0)
    (first : kx * vx + ky * vy = 0) (second : sx * vx + sy * vy = 0) :
    vx = 0 ∧ vy = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (kx * sy - ky * sx) * vx = 0 by
      linear_combination sy * first - ky * second)).resolve_left independent
  · apply (mul_eq_zero.mp (show (kx * sy - ky * sx) * vy = 0 by
      linear_combination kx * second - sx * first)).resolve_left independent

/-- Propagated full-reversal evenness pairs opposite geodesic directions. -/
theorem persistent_even_grazing {dt speed X : ℝ} (positive : 0 < speed)
    (forward : dt + speed * X = 0) (backward : dt - speed * X = 0) :
    dt = 0 ∧ X = 0 := by
  have h : speed * X = 0 := by linarith
  exact ⟨by linarith, (mul_eq_zero.mp h).resolve_left positive.ne'⟩

/-- Two positive-momentum species with a fixed proportional grazing
profile over an interval yield two speed equations for the same function. -/
theorem paired_speed_grazing {dt v₁ v₂ X : ℝ} (apart : v₁ ≠ v₂)
    (first : dt + v₁ * X = 0) (second : dt + v₂ * X = 0) :
    dt = 0 ∧ X = 0 := by
  have h : (v₁ - v₂) * X = 0 := by linear_combination first - second
  have zero := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr apart)
  exact ⟨by simpa [zero] using first, zero⟩

/-- Reflection of the transverse tangent coordinate in the geodesic
transport equation yields two independent restrictions on one template.
`da,db` are the logarithmic amplitude derivatives and `A,B` are the
connection coefficients of the unit director. -/
theorem director_equations {y z f df da db A B : ℝ} (transverse : z ≠ 0)
    (unit : y ^ 2 + z ^ 2 = 1)
    (plus : (y * da + z * db) * f + (y * A + z * B) * z * df = 0)
    (minus : (y * da - z * db) * f - (y * A - z * B) * z * df = 0) :
    y * da * f + B * (1 - y ^ 2) * df = 0 ∧ db * f + A * y * df = 0 := by
  constructor
  · linear_combination (plus + minus) / 2 - B * df * unit
  · apply (mul_eq_zero.mp (show z * (db * f + A * y * df) = 0 by
      linear_combination (plus - minus) / 2)).resolve_left transverse

/-- On the open set of velocities where the linear projection is nonzero,
geodesic invariance of a positive integer power forces its first derivative
to vanish. Continuity then covers the transverse directions. -/
theorem projected_power_rate {s ds : ℝ} (k : ℕ) (away : s ≠ 0)
    (invariant : ((k : ℝ) + 1) * s ^ k * ds = 0) : ds = 0 := by
  apply (mul_eq_zero.mp invariant).resolve_left
  exact mul_ne_zero (by positivity) (pow_ne_zero k away)

/-- A continuous profile on a connected patch cannot jump among countably
many inequivalent rotated shapes in their metric orbit space. -/
theorem countable_shape_rigidity {E : Type*} [MetricSpace E] {S : Set E}
    (connected : IsPreconnected S) (countable : S.Countable) : S.Subsingleton := by
  intro x hx y hy
  let d : E → ℝ := fun z => dist z x
  have continuous : Continuous d := continuous_id.dist continuous_const
  have interval := (connected.image d continuous.continuousOn).Icc_subset
    (Set.mem_image_of_mem d hx) (Set.mem_image_of_mem d hy)
  have small := (countable.image d).mono interval
  have bound : dist y x ≤ 0 := by simpa [d] using small
  exact (dist_eq_zero.mp (le_antisymm bound dist_nonneg)).symm

end PlasmaLean.Design.IntrinsicWallKilling
