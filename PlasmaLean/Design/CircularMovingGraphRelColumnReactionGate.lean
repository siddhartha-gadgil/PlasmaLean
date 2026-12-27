/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionNormal
/-! # Joint Lipschitz calculus for the direct physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
theorem gate (d : Calibrated) (P : Parameters) (C L : ℝ) (h : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v, Kinetic.Packed P C L u → Kinetic.Packed P C L v →
      rawGate d u ∈ Icc 0 1 ∧ |rawGate d u - rawGate d v| ≤ K * ‖u-v‖ := by
  let R := max L (Collision.A + 7000)
  let t := Sensors.radial C h R (le_max_right _ _)
  have eq (u : Cell) (a : Kinetic.Packed P C L u) :
      rawGate d u = (t.theta d).value 0 u := by
    rw [show (t.theta d).value 0 u = _ from t.v.physicalGate_eq d 0 a.box]
    symm
    apply t.raw_gate d a.box
    filter_upwards [a.support] with y hy
    by_cases l : y.2 ∈ closedBall (0:Space) L
    · exact congrArg (fun r => r*u y) (Window.outer_plateau C h _ y.2
        ((mem_closedBall_zero_iff.mp l).trans (le_max_left L (Collision.A+7000)))) |>.trans
        (one_mul _)
    simp [hy l]
  refine ⟨(t.theta d).L,by positivity,fun u v a b => ?_⟩
  rw [eq _ a,eq _ b,← Real.norm_eq_abs]
  exact ⟨(t.theta d).bound _ _,((t.theta d).lip 0).norm_sub_le u v⟩
end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
