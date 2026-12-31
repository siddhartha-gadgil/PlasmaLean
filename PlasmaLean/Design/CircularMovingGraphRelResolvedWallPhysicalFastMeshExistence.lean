/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshSum

/-! # A positive smooth interpolation of a spatial profile with linear derivative cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

namespace Fast
open Mollifier.Residual
variable {R r h : ℝ} {O : Set Space} {Z : Finset Space} {E : Space → Set Space}


/-- The derivative constant stays independent of the number of points
and of the radius R. The cells are disjoint before convolution. -/
theorem mesh (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset Space, ∃ g : Space → Space → ℝ, Mesh R h S g C := by
  classical
  refine ⟨4 * kernelL1,mul_nonneg (by norm_num) l1_pos.le,?_⟩
  intro h u
  let r := h / 4
  have a : 0 < r := div_pos u.1 (by norm_num)
  let B := closedBall (0 : Space) (R + 1 + r)
  have b : IsCompact B := isCompact_closedBall _ _
  obtain ⟨T,o,f,k⟩ := b.finite_cover_balls a
  obtain ⟨E,m,d,i⟩ := pieces f.toFinset r
  have q := fun j y => (m j y).1
  refine ⟨f.toFinset,fun j => Mollifier.fraction r (E j),?_,?_,?_,?_,?_,?_⟩
  · intro j y
    exact (smooth_fraction (isBounded_ball.subset (m j y).2) a).of_le (by simp)
  · intro j _ z
    exact (Mollifier.range a _ z).1
  · intro j y z l
    have v : tsupport (Mollifier.fraction r (E j)) ⊆ closedBall j (2*r) := by
      apply closure_minimal _ isClosed_closedBall
      intro z nz
      by_contra h
      exact nz (fraction_outside a (m j y).1 (by
        intro x xz e
        apply h
        have t := mem_ball.mp ((m j y).2 e)
        have w := mem_ball.mp xz
        rw [dist_comm] at w
        exact mem_closedBall.mpr ((dist_triangle z x j).trans (by linarith only [t,w]))))
    have t := mem_closedBall.mp (v l)
    have j' := mem_closedBall.mp (o (f.mem_toFinset.mp y))
    rw [dist_zero_right] at j'
    have l' := dist_triangle z j 0
    rw [dist_zero_right,dist_zero_right] at l'
    unfold r at t j'
    constructor <;> linarith only [j',t,l',u.1,u.2]
  · intro z
    rw [mesh_total a q d z]
    exact (Mollifier.range a _ z).2
  · intro z l
    rw [mesh_total a q d z,i]
    apply fraction_inside a
    intro x w
    have i : x ∈ B := by
      have e := dist_triangle x z 0
      rw [dist_zero_right,dist_zero_right] at e
      rw [show B = closedBall (0:Space) (R + 1 + r) from rfl,mem_closedBall,dist_zero_right]
      linarith only [mem_ball.mp w,l,e]
    simpa only [f.mem_toFinset] using k i
  intro z
  refine (mesh_slope a q d z).trans_eq ?_
  unfold r
  ring

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
