/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFHalf

/-! # A Lipschitz extension through the flat characteristic boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {L : ℝ≥0} {b : Space → Space}

def foot (x : Space) : Space := x - x 2 • coordVec 2

theorem foot_zero (x : Space) : foot x 2 = 0 := by simp [foot,coordVec]

theorem foot_gap (x : Space) : ‖x - foot x‖ = |x 2| := by
  simp [foot,norm_smul,coordVec]

structure Tangent (L : ℝ≥0) (b : Space → Space) : Prop where
  lip : LipschitzOnWith L b Hbar
  plane : ∀ x : Space, x 2 = 0 → b x 2 = 0

theorem Tangent.normal (h : Tangent L b) {x : Space} (p : x ∈ Hbar) :
    |b x 2| ≤ L * x 2 := by
  have k : foot x ∈ Hbar := (foot_zero x).ge
  have a := (PiLp.norm_apply_le (b x-b (foot x)) 2).trans (h.lip.norm_sub_le p k)
  simpa only [PiLp.sub_apply,h.plane _ (foot_zero x),sub_zero,Real.norm_eq_abs,
    foot_gap,abs_of_nonneg (show 0 ≤ x 2 from p)] using a

theorem triangle (x y z : Space) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem Tangent.across (h : Tangent L b) {x y : Space} (p : 0 ≤ x 2) (n : y 2 < 0) :
    ‖flip b x-flip b y‖ ≤ ↑(3*L) * ‖x-y‖ := by
  have pr : mirror y ∈ Hbar := by change 0 ≤ mirror y 2; simp [n.le]
  have sy := PiLp.norm_apply_le (x-y) 2
  rw [PiLp.sub_apply,Real.norm_eq_abs] at sy
  have sy' : |y 2| ≤ ‖x-y‖ := by
    rw [abs_of_neg n]
    exact le_trans (by linarith) ((le_abs_self _).trans sy)
  have k : foot y ∈ Hbar := (foot_zero y).ge
  have d : ‖x-foot y‖ ≤ ‖x-y‖ + |y 2| := by
    simpa only [foot_gap] using triangle x y (foot y)
  have e : ‖foot y - mirror y‖ = |y 2| := by
    rw [norm_sub_rev,← mirror_fixed (foot_zero y),← map_sub,mirror.norm_map,foot_gap]
  rw [flip,flip,ite_eq_left p,ite_eq_right (not_le.mpr n)]
  refine (triangle _ (b (foot y)) _).trans ?_
  have r : ‖b (foot y) - mirror (b (mirror y))‖ ≤ L * |y 2| := by
    rw [← mirror_fixed (h.plane _ (foot_zero y)),← map_sub,mirror.norm_map,← e]
    exact h.lip.norm_sub_le k pr
  refine (add_le_add ((h.lip.norm_sub_le p k).trans
    (mul_le_mul_of_nonneg_left d L.coe_nonneg)) r).trans ?_
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left sy' L.coe_nonneg]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
