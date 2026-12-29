/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointEnergy

/-! # Conversion and thermal trajectory attached to the recorded reactions -/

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
set_option synthInstance.maxSize 256



/-- Every four-path construction for the recorded fields and plasma
extends to a thermal trajectory for precisely the conversions. -/
theorem Record.extend_helium (rec : d.Record p o draw E₀ B₀ Z F r) (pos : 0 ≤ α 3)
    (u : FourTracks p.E r.system d.a.p P r.cells α) :
    ∃ q : Helium u,
      q.joint.map (Prod.fst ∘ Prod.snd) + survivors u.joint = u.joint ∧
      (∀ᵐ z ∂survivors u.joint, Meeting z ∧ Conserved z ∧ z.2.2.2 = 10) ∧
      q.joint.map Prod.fst = enlargedLaw q.law ∧
      q.joint.map (fun z => (z.2.1,Helium.after z)) =
        (conversions u.joint).prod d.a.p.ash.law ∧
      (∀ᵐ z ∂q.joint, Helium.Arrival z ∧ Helium.Cooling z) := by
  obtain ⟨T,V,l⟩ := rec.kinetic_sde 3 pos
  have a := p.labels.cuts.reg_E
  have g := Distributed.cells r
  obtain ⟨q⟩ := u.helium a g r.certified.thermal (no_initial_fast u) (no_initial_ash r) l
  exact ⟨q,q.complete,q.persists a,q.paths,q.momentum,(q.arrival a).and (q.cooling g)⟩

/-- In particular the extension preserves the stopped conditional
equations for the fast-alpha marginal and the quantitative event count. -/
theorem Record.helium_tracks (rec : d.Record p o draw E₀ B₀ Z F r)
    (pos : ∀ i, 0 ≤ α i) :
    let nominal := p.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) p.E)
    ∃ (u : FourTracks p.E r.system d.a.p P r.cells α) (q : Helium u),
      u.conditional ∧
      u.joint.map (markOf ∘ Prod.fst) = reactions p.E r.system d.a.p P r.cells ∧
      u.joint.real univ = (PulseEvents.count (o.history r) 1).total 10 ∧
      0 < (816.98 / 17589) * nominal ∧
      (816.98 / 17589) * nominal ≤ u.joint.real univ ∧
      q.joint.map (Prod.fst ∘ Prod.snd) + survivors u.joint = u.joint ∧
      (∀ᵐ z ∂survivors u.joint, Meeting z ∧ Conserved z ∧ z.2.2.2 = 10) ∧
      (∀ᵐ z ∂q.joint, Helium.Arrival z ∧ Helium.Cooling z) := by
  intro nominal
  obtain ⟨u,c,m,_,e,z,l⟩ := rec.conditional_tracks pos
  obtain ⟨q,v,w,_,_,t⟩ := rec.extend_helium (pos 3) u
  exact ⟨u,q,c,m,e,z,l,v,w,t⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
