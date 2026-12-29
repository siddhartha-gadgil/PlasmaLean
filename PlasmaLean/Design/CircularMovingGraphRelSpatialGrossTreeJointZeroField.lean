/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTransport

/-! # An empty observer for force-free equations -/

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

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


/-- Zero data satisfy the phase equation with any of the SI velocities. -/
def emptySlot (W : Set Space) (i : Fin 4) : Cuts.Capped W where
  R := 1
  pos := one_pos
  M := 0
  nonneg := le_rfl
  f := 0
  S := 0
  A := 0
  V := SI.speed i
  Ω := 0
  velocity := SI.speed_smooth i
  density := measurable_const
  source := measurable_const
  acceleration := measurable_const
  bd := by simp
  angular := by
    intro h _
    exact ⟨measurable_const,0,ae_of_all _ fun p => by simp⟩
  law := by
    intro h _ g _ _ _ t _ s _
    simp [PhaseMoment.tested,Cuts.part,Cuts.forcing,Cuts.transport]

/-- The auxiliary zero-field observer has no other occupied slots. -/
def fieldFree (W : Set Space) : SI.System W where
  u := emptySlot W
  E := 0
  B := 0
  ν := 0
  velocity := fun _ => rfl
  acceleration := by
    intro i t x p
    simp [emptySlot,SI.force,← crossBilinear_apply]
  scattering := by simp [emptySlot]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
