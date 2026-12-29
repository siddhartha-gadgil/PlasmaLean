/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFused

/-! # A common kinetic reaction record with the four trajectories -/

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


/-- A common reaction population with four measured kinetic paths per
event. The Brownian laws are asserted on their own full populations,
prior to endpoint disintegration. The fields of the charged daughter
and the angular rates of both daughters are the measured ones. -/
structure FourTracks (D : Set Space) (y : SI.System W) (b : Calibrated)
    (P : Parameters) (w : ℝ → Space → Mild.Cell) (α : Fin 6 → ℝ) where
  dLaw : Measure Book
  tLaw : Measure Book
  nLaw : Measure Book
  aLaw : Measure Book
  dDriver : Fin 3 → I → Enlarged → ℝ
  tDriver : Fin 3 → I → Enlarged → ℝ
  nDriver : Fin 3 → I → Enlarged → ℝ
  aDriver : Fin 3 → I → Enlarged → ℝ
  nSlot : Cuts.Capped W
  nSystem : SI.System W
  aSystem : SI.System W
  incoming : Measure Linked
  triple : Measure WithNeutron
  alphas : Measure Renewal.Piece
  joint : Measure Quadruple
  deuterium : WeakSDE D y 0 dLaw dDriver
  tritium : WeakSDE D y 1 tLaw tDriver
  participants : Participants dLaw tLaw (reactions D y b P w) incoming
  neutralEq : Daughter nSlot b P w 5 0 (α 5)
  normalized : NeutronObserver nSystem nSlot (α 5)
  neutron : WeakSDE D nSystem 3 nLaw nDriver
  neutronPaths : JoinedNeutron incoming nLaw triple
  fields : aSystem.E = y.E ∧ aSystem.B = y.B
  spin : aSystem.ν 3 = fun s => α 4 / s^3
  chargedEq : Daughter (aSystem.u 3) b P w 4 (y.u 3).A (α 4)
  fast : WeakSDE D aSystem 3 aLaw aDriver
  histories : AlphaHistories D aSystem b w aLaw aDriver alphas
  alphaPaths : JoinedAlpha triple alphas joint

variable {α : Fin 6 → ℝ} (u : FourTracks D y b P w α)

/-- Mark law, strict lifetimes, four-way contact and physical pointwise
conservation all hold under one measure. -/
theorem FourTracks.realized (d : Regular D) :
    u.joint.map (markOf ∘ Prod.fst) = reactions D y b P w ∧
    (∀ᵐ z ∂u.joint, Meeting z ∧ Conserved z) :=
  ⟨u.alphaPaths.events u.neutronPaths u.participants,
    (u.alphaPaths.meeting u.neutronPaths u.participants d u.deuterium u.tritium
      u.histories).and (u.alphaPaths.conserved u.neutronPaths u.participants)⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
