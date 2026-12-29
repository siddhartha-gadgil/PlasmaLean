/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointProducts

/-! # A common event for the two incoming Brownian histories -/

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

/-- Two full species SDEs with exact conditional pairing at each fusion
event, including both outgoing momenta on one common draw. There is no
claim of Brownian independence after conditioning on removal. -/
theorem Record.kinetic_reactions (rec : d.Record p o draw E₀ B₀ Z F r)
    (ud : 0 ≤ α 0) (ut : 0 ≤ α 1) :
    ∃ X Y U V J, WeakSDE p.E r.system 0 X U ∧ WeakSDE p.E r.system 1 Y V ∧
      Participants X Y (reactions p.E r.system d.a.p P r.cells) J := by
  obtain ⟨_,h⟩ := (rec.enclosed 0).2 1
  obtain ⟨X,U,x⟩ := rec.kinetic_sde 0 ud
  obtain ⟨Y,V,y⟩ := rec.kinetic_sde 1 ut
  obtain ⟨J,w⟩ := realize h.reg (Distributed.cells r) r.certified.thermal x y
  exact ⟨X,Y,U,V,J,x,y,w⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
