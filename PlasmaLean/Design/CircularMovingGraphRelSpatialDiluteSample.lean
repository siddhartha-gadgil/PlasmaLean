/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeanFields

/-! # Choosing the size after specifying all field tolerances -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Relaxation Relaxation.Aperture
variable {τ b c : ℝ} (d : Device τ b)

/-- A metered physical pulse is identified by its reference parameters.
Recording a single witness lets further observations share the same law. -/
structure Sample (x : Zone d.a c 1) (y : Zone d.a c 0.9) (a : ℝ) (α : Fin 6 → ℝ)
    (draw : ℝ≥0) where
  P : Parameters
  P₀ : ℝ
  R : ℝ
  N : ℝ
  Q : ℝ
  L : ℝ
  C : ℝ
  Λ : ℝ
  s : Sensors
  B : Set Space
  lo : ℝ
  hi : ℝ
  E₀ : ℝ
  B₀ : ℝ
  Z : ℝ
  F : ℝ
  hc : P.c = c
  hq : P.q = 0.01
  ql : Q < L
  plan : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ
  cuts : d.markedCuts Λ plan.E plan.U
  observer : Observation plan.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
    (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
  run : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ
  record : d.Record plan observer draw E₀ B₀ Z F run

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
