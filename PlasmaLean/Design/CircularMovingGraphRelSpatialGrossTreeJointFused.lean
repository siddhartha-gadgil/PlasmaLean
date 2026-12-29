/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFour

/-! # Local conservation on the actual four endpoint states -/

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

variable {N : Measure WithNeutron} {X Y V : Measure Book} {J : Measure Linked}
    {μ : Measure Renewal.Piece} {Q : Measure Quadruple} {m : Measure Mark}
    {U₀ U₁ : Fin 3 → I → Enlarged → ℝ}


/-- The measured pre-collision and post-collision endpoint states,
with the neutron momentum converted back into laboratory units. -/
def Conserved (z : Quadruple) : Prop :=
  let f := exitState (deuteron z)
  let g := exitState (triton z)
  let h := Renewal.launch z.2
  let n := unscale (entryState (neutral z))
  h.2.2 + n.2.2 = f.2.2 + g.2.2 ∧
  Collision.H Collision.A h.2.2 + Collision.H Collision.N n.2.2 =
    Collision.H Collision.D f.2.2 + Collision.H Collision.T g.2.2 ∧
  Reaction.increment (fun i => kineticTest (masses i)) (markOf z.1).2.2 = Rel.Q

theorem JoinedAlpha.conserved (a : JoinedAlpha N μ Q) (n : JoinedNeutron J V N)
    (j : Participants X Y (reactions D y b P w) J) : ∀ᵐ z ∂Q, Conserved z := by
  have k := j.conserved
  rw [← n.previous] at k
  have l := (ae_of_ae_map measurable_fst.aemeasurable k).and n.contact
  rw [← a.previous] at l
  filter_upwards [a.contact,ae_of_ae_map measurable_fst.aemeasurable l] with z h e
  have p : entryState (neutral z) = normalize (read Local.neutron (markOf z.1)) := e.2.symm
  unfold Conserved
  rw [p,unscale_normalize,← h]
  exact e.1.2.2.2.2

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
