/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralTracks

/-! # Successive conditional outgoing laws on the actual pulse -/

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

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}


open Kinetic Kinetic.Joint


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512



/-- The incident pair and the reaction mark may be known before
observing the neutron in normalized coordinates. The stopped fast
alpha tests then allow the entire neutron history as well. -/
theorem Record.outgoing_flight (rec : d.Record p o draw E₀ B₀ Z F r)
    (pos : ∀ i, 0 ≤ α i) :
    let nominal := p.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) p.E)
    ∃ (u : FourTracks p.E r.system d.a.p P r.cells α) (q : Helium u),
      Tags.Conditional u.nSystem 3 u.nDriver (u.triple.map Prod.swap) ∧
      Launch.Law u.aSystem 3 u.aDriver u.joint ∧ q.Causal ∧ Timeline.Switched q ∧
      Timeline.Physical q ∧
      (Timeline.law q).map ((markOf ∘ Prod.fst) ∘ Timeline.prior) =
        reactions p.E r.system d.a.p P r.cells ∧
      (Timeline.law q).real univ = (PulseEvents.count (o.history r) 1).total 10 ∧
      0 < (816.98 / 17589) * nominal ∧
      (816.98 / 17589) * nominal ≤ (Timeline.law q).real univ ∧
      (∀ᵐ z ∂survivors u.joint, Meeting z ∧ Conserved z ∧ z.2.2.2 = 10) ∧
      (∀ᵐ z ∂q.joint, Helium.Arrival z ∧ Helium.Cooling z) := by
  intro nominal
  obtain ⟨s,c,_,_,e,z,l⟩ := rec.conditional_tracks pos
  obtain ⟨u,_,n,a,_,_,j⟩ := s.outgoing p.labels.cuts.reg_E c (no_initial_neutron s)
  obtain ⟨q,_,k,_,_,t⟩ := rec.extend_helium (pos 3) u
  have h := (u.realized p.labels.cuts.reg_E).1
  have f := (Timeline.mass q).trans j
  refine ⟨u,q,n,a,q.causal,Timeline.switched q a,
    Timeline.physical q p.labels.cuts.reg_E (Distributed.cells r),?_,f.trans e,z,l.trans_eq f.symm,k,t⟩
  rw [← Measure.map_map (markOf_meas.comp measurable_fst) Timeline.prior_meas,
    (Timeline.forget q).map_eq,h]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
