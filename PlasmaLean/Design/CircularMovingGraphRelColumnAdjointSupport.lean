/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointLine

/-! # Cutoff radius and equivalence of the two-point test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Compensated
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel

namespace Corrector
variable {α B ε : ℝ} {p E V A : Space} (a : Corrector α B)

variable {F : ℝ × ℝ → Space} {x : ℝ × ℝ}

theorem off (ε : ℝ) (E : Space) (h : a.cut.rOut ≤ ‖p‖) : g ε a.H E p = 0 := by
  have t := a.cut.zero_of_le_dist
    (show a.cut.rOut ≤ dist ‖p‖ (0:ℝ) by simpa using h)
  simp [g,H,t]

theorem support (ε : ℝ) (E : Space) :
    tsupport (g ε a.H E) ⊆ closedBall 0 a.cut.rOut := by
  refine closure_minimal ?_ isClosed_closedBall
  intro p hp
  exact mem_closedBall_zero_iff.mpr
    (le_of_not_gt fun h => hp (a.off ε E h.le))

theorem sandwich (ε : ℝ) (h : ‖F x‖ ≤ B) (p : Space) :
    3/4 * (beta x.2 * w ε ‖p‖) ≤ a.weighted ε beta F (x,p) ∧
    a.weighted ε beta F (x,p) ≤ 5/4 * (beta x.2 * w ε ‖p‖) := by
  have t := equivalent p (a.small_g ε h p)
  have b := (beta_pos x.2).le
  change 3/4 * (beta x.2 * Compensated.w ε ‖p‖) ≤ beta x.2 * test ε a.H (F x) p ∧
    beta x.2 * test ε a.H (F x) p ≤ 5/4 * (beta x.2 * Compensated.w ε ‖p‖)
  rw [mul_left_comm (3/4:ℝ),mul_left_comm (5/4:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left t.1 b, mul_le_mul_of_nonneg_left t.2 b⟩

/-- The first harmonic is cancelled exactly throughout the inner ball. -/
theorem core (l : 0 < ‖p‖) (h : ‖p‖ ≤ a.cut.rIn) :
    1 + α/‖p‖^3 * a.H ‖p‖ = 0 := by
  apply core_cancel a.pos l
  exact a.cut.one_of_mem_closedBall (by simpa using h)

theorem rot_weighted (ε : ℝ) (h : ‖F x‖ ≤ B) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) (i : Fin 3) :
    |rot i (fun q => a.weighted ε beta F (x,q)) p| ≤
      beta x.2 * w ε ‖p‖ * (a.C^2 * ‖p‖^2) := by
  have c : AngleTest.curve (fun q => a.weighted ε beta F (x,q)) i p =
      fun s => beta x.2 * w ε ‖p‖ * (1 + AngleTest.curve (g ε a.H (F x)) i p s) := by
    funext s
    have m : ‖AngleTest.orbit i p s‖ = ‖p‖ := (axisRotation i s).norm_map _
    simp only [AngleTest.curve,Function.comp_apply,weighted,test,m,w,mul_assoc]
  have b := mul_nonneg (beta_pos x.2).le (show 0 ≤ w ε ‖p‖ from wp _ _)
  rw [rot,c,deriv_const_mul_field,deriv_const_add,abs_mul,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_left (a.rot_size ε h l u i) b

end Corrector
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
