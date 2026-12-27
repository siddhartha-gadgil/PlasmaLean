/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEntropyDerivative

/-! # Absorption of angular error terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Set Real
open scoped ContDiff
namespace Column.Change

private theorem quarter {a b c : ℝ} (p : 0 ≤ b) (q : 0 ≤ c) (l : a^2 ≤ b*c) :
    a ≤ 1/4*b+c := by
  nlinarith only [l,sq_nonneg (b-4*c),p,q]

variable {r : ℝ} (hr : 0 < r) (d : ℝ)
include hr

/-- Absorb the electric contribution to the angular derivative of the
inverse-radius component, retaining a quarter of the dissipation. -/
theorem electric_young {ν : ℝ} (hν : 0 < ν) (X E : ℝ) :
    |dm r d| * X * E / r^2 ≤ ν * curvature r d * X^2 / 4 + E^2 / (r^3 * ν) := by
  have p := curvature_pos hr d
  rw [div_eq_inv_mul (ν * curvature r d * X^2),← one_div]
  apply quarter (by positivity) (by positivity)
  calc
    _ = |dm r d|^2 * (X^2 * E^2 / r^4) := by ring
    _ ≤ r * curvature r d * (X^2 * E^2 / r^4) :=
      mul_le_mul_of_nonneg_right (dm_sq hr d) (by positivity)
    _ = _ := by field_simp

/-- Absorb the commutator with the difference of angular rates. -/
theorem angular_young {ν : ℝ} (hν : 0 ≤ ν) (X Y C : ℝ) :
    curvature r d * X * Y * C * ν / r ≤ ν * curvature r d * X^2 / 4 +
      C^2 * ν / r * Y^2 := by
  have p := curvature_pos hr d
  rw [div_eq_inv_mul (ν * curvature r d * X^2),← one_div]
  apply quarter (by positivity) (by positivity)
  calc
    _ = curvature r d * (curvature r d * X^2 * Y^2 * C^2 * ν^2 / r^2) := by ring
    _ ≤ r * (curvature r d * X^2 * Y^2 * C^2 * ν^2 / r^2) :=
      mul_le_mul_of_nonneg_right (curvature_le hr d) (by positivity)
    _ = _ := by field_simp

omit hr in
theorem zero_rate (d : ℝ) :
    phi 1 d = √(1+d^2) ∧ HasDerivAt (phi 1) (n 1 d) d ∧
    HasDerivAt (n 1) (curvature 1 d) d ∧ |n 1 d| ≤ 1 ∧ curvature 1 d ∈ Ioc 0 1 := by
  refine ⟨by simp [phi,add_comm],phi_d one_pos d,n_d one_pos d,n_bound one_pos d,
    curvature_pos one_pos d,curvature_le one_pos d⟩

/-- Joint cost with a signed angular difference quotient δ. At least half
of the angular dissipation remains after absorbing both error terms. -/
theorem absorb {ν δ C : ℝ} (hν : 0 < ν) (hδ : |δ| ≤ C * ν / r) (X Y E : ℝ) :
    |curvature r d * X * Y * δ| + |dm r d * X * E / r^2| ≤
      ν * curvature r d * X^2 / 2 + C^2 * ν / r * Y^2 + E^2 / (r^3 * ν) := by
  have p := curvature_pos hr d
  have a := angular_young hr d hν.le |X| |Y| C
  have b := electric_young hr d hν |X| |E|
  rw [sq_abs,sq_abs] at a b
  rw [abs_div,abs_pow,sq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos p,abs_mul,abs_mul]
  have l := mul_le_mul_of_nonneg_left hδ
    (show 0 ≤ curvature r d * |X| * |Y| by positivity)
  rw [← mul_div_assoc, ← mul_assoc _ C ν] at l
  linarith only [a,b,l]

end Column.Change
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
