/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyReaction

/-! # Choosing one family of histories for every measured sample -/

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

end Gross.Tree

namespace Dilute

open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Kinetic Kinetic.Joint Restart.Dilated

variable {τ b c a : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

set_option synthInstance.maxSize 512

open Device Restart.Genealogy Restart.Genealogy.Descendants

/-- A single witness for all later observations. The incident SDEs
live on their full populations. The neutron admits the incident pair
as initial information in its kinetic filtration. -/
structure Sample.Lineage (w : Sample d x y a α draw) where
  tracks : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α
  X : Measure Book
  U : Fin 3 → I → Enlarged → ℝ
  initial : Restart.Arc
  H : Measure Restart.Run
  begun : w.Tagged tracks X U initial H
  prior : Parents tracks H
  children : Descendants prior
  neutron : Tags.Conditional tracks.nSystem 3 tracks.nDriver (tracks.triple.map Prod.swap)

theorem Sample.lineage (w : Sample d x y a α draw) (pos : ∀ i, 0 ≤ α i) :
    Nonempty w.Lineage := by
  have reg := w.plan.labels.cuts.reg_E
  obtain ⟨s,c,_⟩ := w.record.conditional_tracks pos
  obtain ⟨u,_,n,_⟩ := s.outgoing reg c (no_initial_neutron s)
  obtain ⟨X,U,z,H,q,_⟩ := w.record.compensated_alpha (pos 4) u
  obtain ⟨p⟩ := Restart.Genealogy.parents (σ:=u) q
  obtain ⟨T,V,v⟩ := w.record.kinetic_sde 3 (pos 3)
  obtain ⟨l⟩ := p.descendants q reg (Distributed.cells w.run) w.run.certified.thermal
    (no_initial_ash w.run) v
  exact ⟨u,X,U,z,H,q,p,l,n⟩

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
