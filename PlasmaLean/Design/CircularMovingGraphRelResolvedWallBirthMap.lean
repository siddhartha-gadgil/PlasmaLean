/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthTransfer

/-! # Spacetime marginals of production and removal measures -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


variable {W D : Set Space} {s : SI.System W} {z : ℝ → Space → Cell}
    {T U : ℝ} {R : ℝ} {f : Species.Momentum → ℝ} {g : Space → ℝ}


def eventPoint (z : Gross.Tree.Kinetic.State) : ℝ × Space := (z.1,z.2.1)

theorem eventPoint_meas : Measurable eventPoint :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem Balance.map_eq (b : Balance s) (d : Cuts.Regular D) (T U : ℝ) :
    (Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U) (signed s 2)).map eventPoint =
    (Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U) (-signed s 2)).map eventPoint := by
  apply Measure.ext
  intro A a
  rw [← lintegral_indicator_one a,← lintegral_indicator_one a]
  have m : Measurable (A.indicator (1 : ℝ × Space → ℝ≥0∞)) :=
    measurable_one.indicator a
  rw [lintegral_map m eventPoint_meas,lintegral_map m eventPoint_meas]
  exact b.transfer d T U m

theorem Inheritance.map_le {K : ℝ} (b : Inheritance s K) (d : Cuts.Regular D)
    (i : Fin 4) (T U : ℝ) :
    (Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s i T U) (signed s i)).map eventPoint ≤
      ENNReal.ofReal K • (occupied D s 2 T U).map eventPoint := by
  apply Measure.le_iff.mpr
  intro A a
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one a,← lintegral_indicator_one a]
  have m : Measurable (A.indicator (1 : ℝ × Space → ℝ≥0∞)) :=
    measurable_one.indicator a
  rw [lintegral_map m eventPoint_meas,lintegral_map m eventPoint_meas]
  exact b.transfer d i T U m

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
