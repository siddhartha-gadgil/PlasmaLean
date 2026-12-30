/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitPrefix

/-! # Rational interior and exterior witnesses for a continuous trajectory -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Cone

theorem shorten (o : IsOpen A) {f : ℝ → Space}
    (c : ContinuousOn f (Icc a b)) (d : a ≤ b)
    (l : f a ∈ A) (r : f b ∉ closure A) :
    ∃ q s : ℚ, a < q ∧ (q:ℝ) < s ∧ s < b ∧ f q ∈ A ∧ f s ∉ closure A := by
  have lt : a < b := lt_of_le_of_ne d fun e => r (e ▸ subset_closure l)
  obtain ⟨ε,e,h⟩ := Metric.isOpen_iff.mp o _ l
  obtain ⟨δ,p,j⟩ := Metric.continuousWithinAt_iff.mp (c _ (left_mem_Icc.mpr d)) ε e
  obtain ⟨q,i,w⟩ := exists_rat_btwn (lt_min lt (lt_add_of_pos_right _ p) : a < min b (a+δ))
  obtain ⟨x,y⟩ := lt_min_iff.mp w
  obtain ⟨μ,m,n⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ r
  obtain ⟨ρ,v,g⟩ := Metric.continuousWithinAt_iff.mp (c _ (right_mem_Icc.mpr d)) μ m
  obtain ⟨s,k,u⟩ := exists_rat_btwn (max_lt x (sub_lt_self b v) : max (q:ℝ) (b-ρ) < b)
  obtain ⟨z,t⟩ := max_lt_iff.mp k
  refine ⟨q,s,i,z,u,h (mem_ball.mpr (j ⟨i.le,x.le⟩ ?_)),n (mem_ball.mpr
    (g ⟨(i.trans z).le,u.le⟩ ?_))⟩
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr i)]
    linarith only [y]
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr u)]
  linarith only [t]

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
