/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedInventory

/-! # Every cumulative physical fusion reading counts tagged alpha launches -/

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

set_option synthInstance.maxSize 256

variable {w : Sample d x y a α draw}
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    {X : Measure Book} {U : Fin 3 → I → Enlarged → ℝ} {z : Restart.Arc} {H : Measure Restart.Run}


abbrev Sample.Tagged (w : Sample d x y a α draw)
    (u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α)
    (X : Measure Book) (U : Fin 3 → I → Enlarged → ℝ) (z : Restart.Arc) (H : Measure Restart.Run) :=
  Restart.Complete w.plan.E u.aSystem 3 (conversion d.a.p w.run.cells)
    ((reactions w.plan.E w.run.system d.a.p w.P w.run.cells).map
      (read Rel.Kernel.Local.alpha)) X U z H

theorem Sample.tagged_prefix (w : Sample d x y a α draw)
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    (ha : 0 < a) (q : w.Tagged u X U z H)
    {k t : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (ht : t ∈ Duration (a^2)) :
    (Restart.Dilated.law (a^2) H).real
      (admitted (a^2) t (region (a^2) (w.plan.U k))) =
        (clock (a^2) (PulseEvents.count (w.observer.history w.run) k)).total t := by
  have v := (w.plan.labels.cuts.reg k (Ioc_subset_Icc_self hk)).op.measurableSet
  have p := pow_pos ha 2
  rw [admitted_reactions q p v,← u.participants.window measurableSet_Ioc v,
    w.record.paired_prefix u.participants hk (clock_time p ht),clock_total p]

theorem Sample.tagged_paid (w : Sample d x y a α draw)
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    (ha : 0 < a) (q : w.Tagged u X U z H) (cost : ℝ) (pc : 0 ≤ cost)
    {k t : ℝ} (hk : k ∈ Ioc (0:ℝ) 1) (ht : t ∈ Duration (a^2)) :
    ((history (a^2) (PhotonCost.addDebit (w.observer.history w.run) cost pc)).volume k).fusion.total t =
      Fusion.fusionEnergy * (Restart.Dilated.law (a^2) H).real
        (admitted (a^2) t (region (a^2) (w.plan.U k))) := by
  rw [w.tagged_prefix ha q hk ht,clock_total (pow_pos ha 2)]
  exact recorded_fusion (pow_pos ha 2) (w.observer.history w.run) k t

theorem Sample.admitted_full (w : Sample d x y a α draw)
    {u : FourTracks w.plan.E w.run.system d.a.p w.P w.run.cells α}
    (ha : 0 < a) (q : w.Tagged u X U z H) :
    (Restart.Dilated.law (a^2) H).real
        (admitted (a^2) (a^2*10) (region (a^2) (w.plan.U 1))) =
      (Restart.Dilated.law (a^2) H).real univ := by
  have p := pow_pos ha 2
  have b : a^2*10 ∈ Duration (a^2) := ⟨by positivity,le_rfl⟩
  rw [w.tagged_prefix ha q Retain.full_cut b,clock_total p,mul_div_cancel_left₀ _ p.ne',
    Restart.Dilated.mass,← w.record.paired_count u.participants,
    ← u.alphaPaths.mass u.neutronPaths]
  have j := (u.realized w.plan.labels.cuts.reg_E).1
  unfold Measure.real
  rw [q.mass,Measure.map_apply (read_meas Rel.Kernel.Local.Reaction.outlet_alpha)
    MeasurableSet.univ,preimage_univ,← j,
    Measure.map_apply (markOf_meas.comp measurable_fst) MeasurableSet.univ,preimage_univ]

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
