/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointGradient

/-! # Cancellation and the charged strip residual for the angular generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

namespace Corrector
variable {α B ε : ℝ} {p E V A : Space} (a : Corrector α B)

/-- Exact separation of the mismatch between actual and smoothed forcing. -/
theorem split (ε : ℝ) (E p A V : Space) :
    Compensated.drift ε a.H E p A V + α/‖p‖^3 * AngleTest.lap (test ε a.H E) p =
    w ε ‖p‖ * (dg ε a.H E p A V -
      2 * ((1 + α/‖p‖^3 * a.H ‖p‖) + g ε a.H E p) * (w ε ‖p‖ * ⟪p,E⟫) -
      2 * (1 + g ε a.H E p) * (w ε ‖p‖ * (⟪p,V⟫ - ⟪p,E⟫))) := by
  rw [lap_test]
  unfold Compensated.drift g w
  ring

theorem regular_part (ε : ℝ) (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) :
    |2 * ((1 + α/‖p‖^3 * a.H ‖p‖) + g ε a.H E p) * (w ε ‖p‖ * ⟪p,E⟫)| ≤
      2*(a.C+a.C^3)*a.C := by
  have cp := a.positive
  have j : |(1 + α/‖p‖^3 * a.H ‖p‖) + g ε a.H E p| ≤ (a.C+a.C^3)*‖p‖ := by
    refine (abs_add_le _ _).trans ((add_le_add (a.cancel l) (a.g_size ε e l u)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (u.trans a.dominates)
      (show 0 ≤ a.C^2*‖p‖ by positivity)]
  have m : 0 ≤ w ε ‖p‖ := wp _ _
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg m,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm p E).trans
      (mul_le_mul_of_nonneg_left (e.trans a.dominates) l.le)) m) (by positivity)
      (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (wr ε l)
    (show 0 ≤ 2*(a.C+a.C^3)*a.C by positivity) using 1 <;> simp only [w, mul_one]
  ring

variable {η I : ℝ}

theorem strip_part (e : ‖E‖ ≤ B) (l : 0 < ‖p‖)
    (pe : 0 < η) (h : η ≤ ε) (n : 0 ≤ I)
    (err : |⟪p,V⟫ - ⟪p,E⟫| ≤ ‖p‖ * (B*I)) :
    |2 * (1 + g ε a.H E p) * (w ε ‖p‖ * (⟪p,V⟫ - ⟪p,E⟫))| ≤ 4 * B * (I / η) := by
  have b := zero_lt_one.trans_le a.big
  have j : |1 + g ε a.H E p| ≤ 2 := by
    linarith [abs_add_le 1 (g ε a.H E p),abs_one (α := ℝ),a.small_g ε e p]
  have m : 0 ≤ w ε ‖p‖ := wp _ _
  have y : w ε ‖p‖ * ‖p‖ ≤ 1 / η := by
    unfold w Compensated.w
    field_simp
    nlinarith [sq_nonneg (η-‖p‖)]
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg m,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left err m) (by positivity) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right y (show 0 ≤ 4*B*I by positivity)
    using 1 <;> ring

/-- This coefficient is fixed before choosing the strip and regularization widths. -/
def bound := 4*a.C^4 + a.C^4 + 2*(a.C+a.C^3)*a.C + 4*B

theorem bound_pos : 0 < a.bound := by
  have := a.positive
  have := zero_lt_one.trans_le a.big
  unfold bound
  positivity

/-- Generator estimate with derivative A of the smoothed electric force,
and radial component of the error against the true force V. -/
theorem generator (e : ‖E‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B)
    (pe : 0 < η) (h : η ≤ ε) (n : 0 ≤ I) (v : ‖V‖ ≤ B)
    (d : ‖A‖ ≤ B * (1 + I/η))
    (err : |⟪p,V⟫ - ⟪p,E⟫| ≤ ‖p‖ * (B*I)) :
    |Compensated.drift ε a.H E p A V + α/‖p‖^3 * AngleTest.lap (test ε a.H E) p| ≤
      w ε ‖p‖ * (a.bound * (1 + I/η)) := by
  have cp := a.positive
  have b := zero_lt_one.trans_le a.big
  have j : |dg ε a.H E p A V| ≤ 4*a.C^4 + a.C^4*(1+I/η) := by
    refine (a.dg_size ε e l u A V).trans ?_
    have y := u.trans a.dominates
    have z := v.trans a.dominates
    have x := d.trans (mul_le_mul_of_nonneg_right a.dominates (by positivity))
    calc
      _ ≤ 4*a.C^2*a.C*a.C + a.C*a.C^2*(a.C*(1+I/η)) := by gcongr
      _ = _ := by ring
  rw [a.split,abs_mul,abs_of_nonneg (show 0 ≤ w ε ‖p‖ from wp _ _)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add j (a.regular_part ε e l u)))
      (a.strip_part e l pe h n err)).trans ?_)) (wp _ _)
  unfold bound
  linarith only [show 0 ≤ (4*a.C^4 + 2*(a.C+a.C^3)*a.C)*(I/η) by positivity,b]

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
