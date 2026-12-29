/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogySample

/-! # Physical counts on the common marked law -/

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

namespace Sample.Lineage

variable {w : Sample d x y a α draw} (s : w.Lineage)

def law := s.children.physical (a^2)

theorem finite : IsFiniteMeasure s.law :=
  s.children.physical_finite s.begun _

theorem census (ha : 0 < a) : w.Census s.tracks s.H :=
  w.census ha s.begun

theorem count_prefix (ha : 0 < a) {k t : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Duration (a^2)) :
    s.law.real (fast ⁻¹' admitted (a^2) t (region (a^2) (w.plan.U k))) =
      (clock (a^2) (PulseEvents.count (w.observer.history w.run) k)).total t := by
  have h := (w.plan.labels.cuts.reg k (Ioc_subset_Icc_self hk)).op.measurableSet
  have v : MeasurableSet (admitted (a^2) t (region (a^2) (w.plan.U k))) :=
    admitted_meas (a^2) t (h.preimage (back_meas (a^2)))
  rw [← w.tagged_prefix ha s.begun hk ht,← (s.children.physical_fast s.begun (a^2)).map_eq]
  unfold law
  simp only [Measure.real_def,Measure.map_apply fast_meas v]

theorem total :
    s.law.real univ = (a^2)^2 * s.tracks.incoming.real univ := by
  have m := s.tracks.participants.events
  have z : Measurable (fun v : Linked => v.1.1) := measurable_fst.fst
  rw [law,s.children.physical_mass s.begun]
  congr 1
  rw [Measure.real_def,s.begun.mass,Measure.map_apply
    (read_meas Rel.Kernel.Local.Reaction.outlet_alpha) MeasurableSet.univ,preimage_univ,
    ← m,Measure.map_apply z MeasurableSet.univ,preimage_univ]
  rfl

theorem count_total :
    s.law.real univ = (a^2)^2 * (PulseEvents.count (w.observer.history w.run) 1).total 10 :=
  s.total.trans (congrArg ((a^2)^2 * ·) (w.record.paired_count s.tracks.participants))

theorem count_lower (ha : 0 < a) :
    let nominal := w.plan.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*w.Λ) ⁻¹' core d.v.S d.v.w) w.plan.E)
    0 < (a^2)^2 * ((816.98/17589)*nominal) ∧
    (a^2)^2 * ((816.98/17589)*nominal) ≤ s.law.real univ := by
  intro nominal
  have p := pow_pos (pow_pos ha 2) 2
  have u := w.record.paired_lower s.tracks.participants
  rw [s.total]
  exact ⟨mul_pos p u.1,mul_le_mul_of_nonneg_left u.2 p.le⟩

end Sample.Lineage

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
