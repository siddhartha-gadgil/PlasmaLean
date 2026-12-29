/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAsh

/-! # Converted helium has no subsequent removal term -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


theorem ash_source_nonneg (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (t : ℝ) (x : Space) : ∀ᵐ v ∂PhaseMoment.cap (y.u 3).R, 0 ≤ (y.u 3).S t x v := by
  have e := g.packed t (Spatial.back x)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (h.source 3 t x),
    ae_restrict_of_ae (ash_slot e b)] with v j s k
  change (10:ℝ)^20 * rawLaw b P (w t (Spatial.back x)) (3,v) =
    (ball (0:Space) (y.u 3).R).indicator ((y.u 3).S t x) v at s
  rw [s,indicator_of_mem j] at k
  rw [k]
  exact mul_nonneg (turnover_nonneg e b) (b.ash.window.nonneg v)

theorem no_ash_sink (g : Operation.Cells P M L w) (h : Thermal y b P w) (D : Set Space) :
    removed D y 3 = 0 := by
  have s (t : ℝ) (x : Space) : sinkSlice y 3 t x = 0 := by
    unfold sinkSlice
    rw [← withDensity_zero (μ:=PhaseMoment.cap (y.u 3).R)]
    apply withDensity_congr_ae
    filter_upwards [ash_source_nonneg g h t x] with v k
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr k)
  ext T k
  rw [removed_apply D y 3 k]
  simp [s]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
