/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineArc

/-! # One pathwise electric-work and position balance through the transition -/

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


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


/-- Quantities on an actual conversion boundary. -/
structure Boundary (z : Converted) : Prop where
  start : (z.1.1 first).1 = z.2.1.2.2.2
  finish : (z.1.1 last).1 = 10
  site : particlePosition z.2.1.2.1.1 z.2.1.2.2.2 =
    particlePosition z.1.1 z.2.1.2.2.2
  entry : particleMomentum z.1.1 z.2.1.2.2.2 = Helium.after z

theorem boundary (q : Helium s) (d : Regular D) : ∀ᵐ z ∂q.joint, Boundary z := by
  filter_upwards [q.arrival d] with z h
  obtain ⟨_,_,_,_,_,_,k,e,f⟩ := h
  refine ⟨congrArg Prod.fst k,f,?_,?_⟩
  · exact (congrArg (fun u : State => u.2.1) e).symm
  exact congrArg (fun u : State => u.2.2) (e.trans k.symm)

theorem valid_segments (q : Helium s) :
    ∀ᵐ z ∂s.joint, FlightSegment s.aSystem 3 z.2 ∧ valid z.2 := by
  have h := s.histories.partition.lengths
  rw [← q.all_fast] at h
  exact q.segments.and (ae_of_ae_map measurable_snd.aemeasurable h)

def accounted (z : Outcome) (r : ℝ) := kinetic z r + loss z r

def Balances (y : SI.System W) (z : Outcome) : Prop :=
  Balance (position z) (velocity z) (birth z) 10 ∧
    Balance (accounted z) (power y z) (birth z) 10

theorem converted_balances {z : Converted}
    (k : FlightSegment s.aSystem 3 z.2.1.2) (l : valid z.2.1.2)
    (h : Boundary z) (p : Motion y 3 z.1.1) : Balances y (Sum.inr z) := by
  have i := k.life.2.1.le
  have j := k.life.2.2.2
  have a := displacement k.motion l.1 l.2.2
  have b := displacement p h.start.le h.finish.ge
  refine ⟨a.transit b i j h.site,?_⟩
  let r := z.2.1.2.2.2
  let δ := particleEnergy 3 z.2.1.2.1.1 r - particleEnergy 3 z.1.1 r
  have u := work_same s k.motion l.1 l.2.2
  have v := (work p h.start.le h.finish.ge).shift δ
  have e : accounted (Sum.inr z) =
      splitAt r (particleEnergy 3 z.2.1.2.1.1) (fun t => particleEnergy 3 z.1.1 t + δ) := by
    funext t
    by_cases g : z.2.1.2.2.2 < t <;> simp [accounted,kinetic,activeOn,loss,splitAt,g,δ,r]
  rw [e]
  exact u.transit v i j (by unfold δ r; ring)

theorem balances (q : Helium s) (d : Regular D) : ∀ᵐ z ∂law q, Balances y z := by
  rw [law,ae_add_measure_iff]
  refine ⟨left_embed.ae_map_iff.mpr ?_,right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards [ae_restrict_of_ae (valid_segments q),q.persists d] with z j a
    obtain ⟨k,l⟩ := j
    have b := a.2.2.symm.trans_le l.2.2
    exact ⟨displacement k.motion l.1 b,(work_same s k.motion l.1 b).shift 0⟩
  filter_upwards [q.inherited (valid_segments q),boundary q d,q.causal.equation] with z f h p
  exact converted_balances f.1 f.2 h p.1

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
