/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionPairs

/-! # Two-body scaling for losses and both daughter charts -/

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


open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace ReactionLaw

variable {k : ℝ} (b : Calibrated) (P : Parameters) (u : Cell)

open Collision

theorem removal_eq (K : Space × Space → ℝ) (f g : Space → ℝ) (z : Space) :
    removal volume K (fun p => k⁻¹ * f p) (fun p => k⁻¹ * g p) z =
      k⁻¹^2 * removal volume K f g z := by
  have h : hazard volume K (fun p => k⁻¹ * g p) z = k⁻¹ * hazard volume K g z := by
    unfold Kernel.Local.hazard
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [removal,removal,h]
  ring

theorem daughter_eq {out : Space × Space → Bath.Direction → Space} (a : ProductChart out)
    (f g : Space → ℝ) (z : Space) :
    a.source P.c P.q (fun p => k⁻¹ * f p) (fun p => k⁻¹ * g p) z =
      k⁻¹^2 * a.source P.c P.q f g z := by
  rw [ProductChart.source,ProductChart.source,ProductChart.marginal,ProductChart.marginal,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with d
  simp only [ProductChart.full,ProductChart.lift,pairDensity]
  ring

def binary (P : Parameters) (f : Phase) :=
  Kernel.Local.Reaction.physical P (fun p => f (0,p)) (fun p => f (1,p))

theorem binary_eq (z : Species.Momentum) :
    binary P (population k u) z = k⁻¹^2 *
      Kernel.Local.Reaction.physical P (fun p => u (0,p)) (fun p => u (1,p)) z := by
  simp only [binary,Kernel.Local.Reaction.physical,place,population,daughter_eq,removal_eq,
    mul_sub,mul_add,mul_ite,mul_zero]

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
