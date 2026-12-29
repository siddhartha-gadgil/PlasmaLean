/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTotal

/-! # Cumulative counts on every measured cut and prefix -/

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

variable {X Y : Measure Book} {J : Measure Linked}
    (rec : d.Record p o draw E₀ B₀ Z F r)
    (j : Participants X Y (reactions p.E r.system d.a.p P r.cells) J)

include rec j

/-- The paired law realizes every entry of the measured count history. -/
theorem Record.paired_prefix {k t : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 10) :
    J.real (stamp ⁻¹' Joint.window (Ioc 0 t) (p.U k)) =
      (PulseEvents.count (o.history r) k).total t := by
  have m := Ioc_subset_Icc_self hk
  have w := p.labels.cuts.reg k m
  have e : p.U k ⊆ p.E := by
    rw [← p.labels.cuts.last]
    exact p.labels.cuts.mono m (right_mem_Icc.mpr zero_le_one) hk.2
  rw [j.window measurableSet_Ioc w.op.measurableSet]
  exact prefix_count (Distributed.cells r) r.certified.thermal w e _
    (rec.readings.events k hk) ht

/-- The operating count in the last cut is the total mass of the joint law. -/
theorem Record.paired_count :
    J.real univ = (PulseEvents.count (o.history r) 1).total 10 := by
  have w := p.labels.cuts.reg_E
  rw [j.total (Distributed.cells r) r.certified.thermal w.op.measurableSet]
  apply prefix_count (Distributed.cells r) r.certified.thermal w Subset.rfl _
    _ (by constructor <;> norm_num)
  intro s hs
  rw [rec.readings.events 1 Retain.full_cut s hs,p.labels.cuts.last]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
