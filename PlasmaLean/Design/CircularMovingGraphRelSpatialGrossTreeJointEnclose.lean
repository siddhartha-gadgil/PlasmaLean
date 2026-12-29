/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointGuard

/-! # Enclosing the exact daughter histories on the same measured region -/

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


/-- Spatial support of the six-slot cell controls any kinetic observer
whose selected slot vanishes in empty cells. -/
theorem Record.slot_enclosed (rec : d.Record p o draw E₀ B₀ Z F r)
    {u : SI.System (Dilation.back (SI.light*Λ) ⁻¹' d.W)} {i : Fin 4}
    (h : Kinetic.Joint.Clear (u.u i) r.cells) : Enclosed p.E u i := by
  refine ⟨rec.admitted.energy.1,fun w => ?_⟩
  refine ⟨_,p.labels.cuts.reg_E,subset_closure.trans p.labels.wall,
    p.labels.cuts.reg_E.bd.isCompact_closure.of_isClosed_subset
      isClosed_cthickening (p.buffer.trans subset_closure),p.buffer,?_⟩
  intro t ht
  have j := r.clear.si.exterior t ht
  rw [CompleteRun.scale_preimage] at j
  filter_upwards [j] with x hz hx
  exact h.flow w (hz hx)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
