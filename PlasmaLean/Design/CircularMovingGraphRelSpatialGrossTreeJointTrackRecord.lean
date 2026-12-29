/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTracks

/-! # Positive measured D–T reactions with both continuous product tracks -/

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

open Kinetic Kinetic.Joint


/-- The same calibrated population lower bound holds for the law
of quadruples, without assigning any positive mass to a product of
zero lifetime. The counted law carries the complete common mark and
the four trajectories. -/
theorem Record.kinetic_tracks (rec : d.Record p o draw E₀ B₀ Z F r)
    (pos : ∀ i, 0 ≤ α i) :
    let nominal := p.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) p.E)
    ∃ u : FourTracks p.E r.system d.a.p P r.cells α,
      u.joint.map (markOf ∘ Prod.fst) = reactions p.E r.system d.a.p P r.cells ∧
      (∀ᵐ z ∂u.joint, Meeting z ∧ Conserved z) ∧
      u.joint.real univ = (PulseEvents.count (o.history r) 1).total 10 ∧
      0 < (816.98 / 17589) * nominal ∧
      (816.98 / 17589) * nominal ≤ u.joint.real univ := by
  intro nominal
  obtain ⟨D,T,D₀,T₀,J,h,k,j⟩ := rec.kinetic_reactions (pos 0) (pos 1)
  obtain ⟨v,e,n,a,Y,B₁,V,t,l⟩ := rec.join_neutron pos j
  obtain ⟨z,u,f,g,w,X,A₁,q⟩ := rec.fast_sde pos
  have hist := alpha_histories p.labels.cuts.reg_E (Distributed.cells r) w q
  obtain ⟨Z,hz⟩ := join_alpha p.labels.cuts.reg_E (Distributed.cells r) r.certified.thermal
    w hist j l
  let s : FourTracks p.E r.system d.a.p P r.cells α :=
    ⟨D,T,Y,X,D₀,T₀,B₁,A₁,v,n,z,J,V,pieces z d.a.p r.cells X,Z,
      h,k,j,e,a,t,l,⟨u,f⟩,g,w,q,hist,hz⟩
  have r₀ := s.realized p.labels.cuts.reg_E
  have r₁ : s.joint.real univ = J.real univ := hz.mass l
  refine ⟨s,r₀.1,r₀.2,r₁.trans (rec.paired_count j),?_⟩
  rw [r₁]
  exact rec.paired_lower j

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
