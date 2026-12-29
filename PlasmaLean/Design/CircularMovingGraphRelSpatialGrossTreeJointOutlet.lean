/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointParticipants

/-! # A single physical draw for both removals and both daughters -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

/-- Restore the SI number unit and apply exactly one reaction gate. -/
def strength (b : Calibrated) (u : Mild.Cell) := 10^20 * rawGate b u

/-- Nonnegative physical scale on a packed cell. -/
theorem strength_nonneg (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    0 ≤ strength b u := by
  rw [strength,← (Operation.cover h).gate b 0]
  exact mul_nonneg (by norm_num) (((Operation.witness h.nonneg L).theta b).bound 0 u).1

/-- Local law before choosing one of the four outlets. -/
def localDraw (b : Calibrated) (P : Parameters) (u : Mild.Cell) : Measure Draw :=
  (draws.restrict (Local.active P.c)).withDensity (fun d =>
    ENNReal.ofReal (strength b u * Reaction.weight P u d))

/-- The momentum measure with a nonnegative density. -/
def momentum (f : Space → ℝ) : Measure Space :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- An outlet recovers its exact activated density, including the SI unit. -/
theorem outlet_map {out : Reaction.Outcome} (o : Outlet out)
    (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    (localDraw b P u).map (Function.uncurry out) =
      momentum (fun z => strength b u * Reaction.density P out u z) := by
  have p := strength_nonneg h b
  obtain ⟨i,c,r⟩ := o.regular P u
  have A : Measurable (fun d => ENNReal.ofReal (Reaction.weight P u d)) :=
    (Reaction.event P u).meas.ennreal_ofReal
  have B : Measurable (fun d => ENNReal.ofReal (Reaction.density P out u d)) :=
    r.meas.ennreal_ofReal
  unfold localDraw momentum
  simp_rw [ENNReal.ofReal_mul p]
  erw [withDensity_smul (ENNReal.ofReal (strength b u)) A,Measure.map_smul _ o.cont.measurable.aemeasurable,
    withDensity_smul (ENNReal.ofReal (strength b u)) B]
  congr 1
  have e : (volume : Measure Space).withDensity
      (fun z => ENNReal.ofReal (Reaction.density P out u z)) = Reaction.law P out u := by
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ c)
    filter_upwards [Measure.rnDeriv_lt_top (Reaction.law P out u) volume] with x t
    exact ENNReal.ofReal_toReal t.ne
  rw [e,Reaction.law,gain_active]
  rfl

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
