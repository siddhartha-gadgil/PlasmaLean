/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointWitness

/-! # Almost sure four-history contact and conserved reaction count -/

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


theorem JoinedAlpha.meeting (a : JoinedAlpha N μ Q) (n : JoinedNeutron J V N)
    (j : Participants X Y m J) (d : Regular D) (p : WeakSDE D y 0 X U₀)
    (q : WeakSDE D y 1 Y U₁) (b₀ : AlphaHistories D z b w F U μ) :
    ∀ᵐ z ∂Q, Meeting z := by
  have h := (j.times d p q).and (j.contact p q)
  rw [← n.previous] at h
  have k := ((ae_of_ae_map measurable_fst.aemeasurable h).and n.birth).and n.contact
  rw [← a.previous] at k
  have l : ∀ᵐ w ∂fastBorn μ, FlightSegment z 3 w := ae_restrict_of_ae b₀.motions
  rw [← a.paths] at l
  filter_upwards [a.contact,ae_of_ae_map measurable_fst.aemeasurable k,
    ae_of_ae_map measurable_snd.aemeasurable l] with v e h g
  obtain ⟨⟨⟨⟨d₁,d₂,t₁,t₂⟩,_,u,v'⟩,f,n',l,z'⟩,w⟩ := h
  have c : v.2.2.1 = (markOf v.1).1 := g.start.symm.trans (congrArg Prod.fst e.symm)
  have b : (entryState (neutral v)).1 = (markOf v.1).1 := congrArg Prod.fst w.symm
  refine ⟨f,n',d₁,d₂,t₁,t₂,b,z',c,c.symm.trans_lt g.life.2.1,g.life.2.2.2,u,v',l,?_⟩
  change travel v.2.1.1 (markOf v.1).1 = _
  rw [← c]
  exact e.symm

theorem JoinedAlpha.events (a : JoinedAlpha N μ Q) (n : JoinedNeutron J V N)
    (j : Participants X Y m J) : Q.map (markOf ∘ Prod.fst) = m := by
  rw [← Measure.map_map markOf_meas measurable_fst,a.previous,n.events j]

theorem JoinedAlpha.mass (a : JoinedAlpha N μ Q) (n : JoinedNeutron J V N) :
    Q.real univ = J.real univ := by
  have l := congrArg (fun v : Measure WithNeutron => v univ) a.previous
  have h := congrArg (fun v : Measure Linked => v univ) n.previous
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at l h
  exact congrArg ENNReal.toReal (l.trans h)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
