/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSplitEnd

/-! # Joint laws of the two fuel and two product trajectories -/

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


abbrev Quadruple := WithNeutron × Renewal.Piece

def markOf (x : WithNeutron) : Mark := event x.1

theorem markOf_meas : Measurable markOf := measurable_fst.fst.fst

/-- Every fusion is given one full alpha segment. Conversely all
post-initial fast-alpha segments are accounted for by these fusions. -/
structure JoinedAlpha (N : Measure WithNeutron) (μ : Measure Renewal.Piece)
    (Q : Measure Quadruple) : Prop where
  finite : IsFiniteMeasure Q
  previous : Q.map Prod.fst = N
  paths : Q.map Prod.snd = fastBorn μ
  contact : ∀ᵐ z ∂Q, read Local.alpha (markOf z.1) = Renewal.launch z.2

variable {N : Measure WithNeutron} {X Y V : Measure Book} {J : Measure Linked}
    {μ : Measure Renewal.Piece} {Q : Measure Quadruple} {m : Measure Mark}

theorem JoinedNeutron.events (n : JoinedNeutron J V N)
    (j : Participants X Y m J) : N.map markOf = m := by
  change N.map (event ∘ Prod.fst) = m
  rw [← Measure.map_map (show Measurable event from measurable_fst.fst) measurable_fst,
    n.previous]
  exact j.events

theorem join_alpha (d : Regular D) (g : Operation.Cells P M L w) (h : Thermal y b P w)
    {A : PhaseMoment.Field Space} (e : Daughter (z.u 3) b P w 4 A κ)
    (a : AlphaHistories D z b w F U μ)
    (j : Participants X Y (reactions D y b P w) J)
    (n : JoinedNeutron J V N) : ∃ Q, JoinedAlpha N μ Q := by
  have := a.partition.finite
  have := n.finite
  have : IsFiniteMeasure (fastBorn μ) := by unfold fastBorn; infer_instance
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Renewal.Piece := inferInstance
  have k : N.map (read Local.alpha ∘ markOf) = (fastBorn μ).map Renewal.launch := by
    rw [← Measure.map_map (read_meas Reaction.outlet_alpha) markOf_meas,n.events j,
      alpha_map g h e,fastBorn_map a d g]
  obtain ⟨Q,v,l,p,r⟩ := join ((read_meas Reaction.outlet_alpha).comp markOf_meas) launch_meas k
  exact ⟨Q,v,l,p,r⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
