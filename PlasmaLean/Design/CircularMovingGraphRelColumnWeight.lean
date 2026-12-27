/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces
public import PlasmaLean.Design.CircularMovingGraphCompensatedLog

/-! # Two-point comparisons for the angular diffusion and momentum weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change

/-- The inverse-square weight used by the corrected angular tests. -/
abbrev w := Compensated.w

variable {r s η α : ℝ}

/-- Two radii within the two-point scale and away from the origin. -/
theorem radii (p : 0 < η) (h : 2*η < r) (d : |s-r| ≤ η) :
    0 < r ∧ 0 < s ∧ r ≤ 2*s ∧ s ≤ 2*r := by
  obtain ⟨l,u⟩ := abs_le.mp d
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem rate_le (a : 0 ≤ α) (l : 0 < r) (u : 0 < s) (c : r ≤ 2*s) :
    α/s^3 ≤ 8*(α/r^3) := by
  have t := pow_le_pow_left₀ l.le c 3
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left t a]

/-- Two-sided comparison including the collisionless slot. -/
theorem rate_compare (a : 0 ≤ α) (p : 0 < η) (h : 2*η < r) (d : |s-r| ≤ η) :
    α/s^3 ≤ 8*(α/r^3) ∧ α/r^3 ≤ 8*(α/s^3) := by
  obtain ⟨l,u,b,c⟩ := radii p h d
  exact ⟨rate_le a l u b, rate_le a u l c⟩

/-- The radial commutator in the simultaneous-rotation entropy calculation. -/
theorem rate_difference (a : 0 ≤ α) (p : 0 < η) (h : 2*η < r) (d : |s-r| ≤ η) :
    |(α/s^3 - α/r^3)/η| ≤ 14*(α/r^3)/r := by
  obtain ⟨l,u,b,_⟩ := radii p h d
  have e : (α/s^3 - α/r^3)/η =
      α * (r-s) * (r^2 + r*s + s^2) / (η * s^3 * r^3) := by
    field_simp
    ring
  rw [e,abs_div,abs_mul,abs_mul,abs_of_nonneg a, abs_sub_comm r s,
    abs_of_pos (show 0 < r^2 + r*s + s^2 by positivity),
    abs_of_pos (show 0 < η*s^3*r^3 by positivity)]
  have t : r^2 + r*s + s^2 ≤ 7*s^2 := by
    nlinarith [pow_le_pow_left₀ l.le b 2, mul_le_mul_of_nonneg_right b u.le]
  calc
    _ ≤ α * η * (7*s^2) / (η*s^3*r^3) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left b a]

private theorem weight_le (ε : ℝ) (l : 0 < r) (u : 0 < s) (c : r ≤ 2*s) :
    w ε s ≤ 4*w ε r := by
  unfold w Compensated.w
  field_simp
  nlinarith [pow_le_pow_left₀ l.le c 2, sq_nonneg ε]

/-- Comparison of the two weights for every regularization scale. -/
theorem weight_compare (ε : ℝ) (p : 0 < η) (h : 2*η < r) (d : |s-r| ≤ η) :
    w ε s ≤ 4*w ε r ∧ w ε r ≤ 4*w ε s := by
  obtain ⟨l,u,b,c⟩ := radii p h d
  exact ⟨weight_le ε l u b,weight_le ε u l c⟩

/-- Also valid within the removed core when the shift is below the regularization scale. -/
theorem weight_shift {ε : ℝ} (p : 0 < ε) (d : |s-r| ≤ ε) :
    w ε s ≤ 3*w ε r := by
  have a : (s-r)^2 ≤ ε^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg (s-r)) d 2
  unfold w Compensated.w
  field_simp
  nlinarith [sq_nonneg (r-2*s),sq_nonneg s]

private theorem cost_le {ε : ℝ} (l : 0 < r) (u : 0 < s)
    (b : r ≤ 2*s) (v : w ε s ≤ 4*w ε r) : w ε s/s ≤ 8*(w ε r/r) := by
  have n := Compensated.wp ε r
  change 0 ≤ w ε r at n
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right v l.le,mul_le_mul_of_nonneg_left b n]

/-- Comparison for the square-energy multiplier in (5). -/
theorem cost_compare (ε : ℝ) (p : 0 < η) (h : 2*η < r) (d : |s-r| ≤ η) :
    w ε s/s ≤ 8*(w ε r/r) ∧ w ε r/r ≤ 8*(w ε s/s) := by
  obtain ⟨l,u,b,c⟩ := radii p h d
  obtain ⟨i,j⟩ := weight_compare ε p h d
  exact ⟨cost_le l u b i,cost_le u l c j⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
