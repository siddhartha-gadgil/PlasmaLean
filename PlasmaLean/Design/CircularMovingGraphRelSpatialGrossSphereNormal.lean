/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios

/-! # A regular point of the round observation surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross
open Real

theorem sphere_normal : normal spherePoint (π,π) ≠ 0 := by
  have m := (sphere_smooth.differentiable (by norm_num) (π,π)).hasFDerivAt
  have e : HasDerivAt (fun t : ℝ => (t,π)) ((1:ℝ),(0:ℝ)) π :=
    (hasDerivAt_id π).prodMk (hasDerivAt_const π π)
  have f : HasDerivAt (fun t : ℝ => (π,t)) ((0:ℝ),(1:ℝ)) π :=
    (hasDerivAt_const π π).prodMk (hasDerivAt_id π)
  have a : HasDerivAt (fun t => spherePoint (t,π)) (fderiv ℝ spherePoint (π,π) (1,0)) π :=
    HasFDerivAt.comp_hasDerivAt (l := spherePoint) π m e
  have b : HasDerivAt (fun t => spherePoint (π,t)) (fderiv ℝ spherePoint (π,π) (0,1)) π :=
    HasFDerivAt.comp_hasDerivAt (l := spherePoint) π m f
  have d : HasDerivAt (fun t : ℝ => t/2) (1/2) π := (hasDerivAt_id π).div_const 2
  have p := a.unique (hasDerivAt_space3
    ((hasDerivAt_cos π).const_mul (sin (π/2))) ((hasDerivAt_sin π).const_mul (sin (π/2)))
    (hasDerivAt_const π (cos (π/2))))
  have q := b.unique (hasDerivAt_space3 (d.sin.mul_const (cos π)) (d.sin.mul_const (sin π)) d.cos)
  rw [normal,p,q]
  intro h
  have z := congrArg (fun y : Space => y 0) h
  norm_num [cross,crossProduct] at z

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
