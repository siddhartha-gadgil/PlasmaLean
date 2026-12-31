/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshPieces

/-! # Local mass controls the derivative of each smooth weight -/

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


theorem fraction_slope (p : 0 < r) (m : MeasurableSet O) (z : Space) :
    ‖fderiv ℝ (Mollifier.fraction r O) z‖ ≤
      kernelSlope / r ^ 4 * volume.real (O ∩ closedBall z (2*r)) := by
  have i := slope_pos
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds z p] with x hx
  have e : ‖z-x‖ ≤ r := by rw [← dist_eq_norm,dist_comm]; exact (mem_ball.mp hx).le
  let g (y : Space) := Mollifier.density r (x-y) - Mollifier.density r (z-y)
  let D := closedBall z (2*r)
  have a : ∀ y ∉ D, g y = 0 := by
    intro y h
    obtain ⟨l,j⟩ := region_two p e h
    simp [g,l,j]
  have q : ∀ᵐ y ∂volume.restrict O |>.restrict D, ‖g y‖ ≤ kernelSlope/r^4 * ‖x-z‖ :=
    ae_of_all _ fun y => density_delta p x z y
  have f : (volume.restrict O) D < ⊤ :=
    (Measure.restrict_le_self (μ:=volume) (s:=O) D).trans_lt measure_closedBall_lt_top
  have u := norm_setIntegral_le_of_norm_le_const_ae f q
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero a,
    Measure.real,Measure.restrict_apply' m,inter_comm] at u
  change ‖(∫ y in O, Mollifier.density r (x-y)) - ∫ y in O, Mollifier.density r (z-y)‖ ≤ _
  rw [← integral_sub (Mollifier.shift p x).integrableOn (Mollifier.shift p z).integrableOn]
  apply u.trans_eq
  simp only [D,Measure.real]
  ring

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
