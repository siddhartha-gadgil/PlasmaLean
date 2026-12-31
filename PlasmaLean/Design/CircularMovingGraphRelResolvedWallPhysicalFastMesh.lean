/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastTrial

/-! # A spatial partition for interpolating local reaction profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Positive interpolation weights supported at scale h. They give an
exact partition over the launch and have a bound on summed first
derivatives which is independent of the number of points. -/
structure Mesh (R h : ℝ) (S : Finset Space) (g : Space → Space → ℝ) (C : ℝ) : Prop where
  smooth : ∀ j ∈ S, ContDiff ℝ 1 (g j)
  sign : ∀ j ∈ S, ∀ z, 0 ≤ g j z
  near : ∀ j ∈ S, ∀ z ∈ tsupport (g j), dist z j ≤ h ∧ ‖z‖ ≤ R+2
  sum : ∀ z, ∑ j ∈ S, g j z ≤ 1
  one : ∀ z, ‖z‖ < R+1 → ∑ j ∈ S, g j z = 1
  slope : ∀ z, ∑ j ∈ S, ‖fderiv ℝ (g j) z‖ ≤ C/h

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
