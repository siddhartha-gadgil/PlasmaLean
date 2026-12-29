/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAshDensity

/-! # Each instantaneous counted birth is represented by one of the two helium populations -/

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

theorem thermal (ha : 0 < a) {t : ℝ} (ht : t ∈ Duration (a^2)) :
    (s.law.restrict (present (a^2) t)).map (fun z => phaseAt (a^2) (ash z) t) =
      liveSample (a^2) w.plan.E w.run.system 3 t :=
  s.children.ash_density s.begun w.plan.labels.cuts.reg_E (pow_pos ha 2) ht

theorem inventory (ha : 0 < a) {t : ℝ} (ht : t ∈ Duration (a^2)) :
    (clock (a^2) (PulseEvents.count (w.observer.history w.run) 1)).total t =
      (liveSample (a^2) w.plan.E s.tracks.aSystem 3 t).real univ +
        (liveSample (a^2) w.plan.E w.run.system 3 t).real univ := by
  have p := pow_pos ha 2
  have h := ((s.census ha).2.2.2.2 t ht).1
  rw [h,← left_mass s.begun p ht.2,← s.thermal ha ht]
  congr 1
  rw [← (s.children.physical_fast s.begun (a^2)).map_eq,Measure.real_def,
    Measure.map_apply fast_meas (leftBefore_meas _ _),Measure.real_def,
    Measure.map_apply (show Measurable (fun z => phaseAt (a^2) (ash z) t) from
      (Restart.Dilated.phase_meas _ _).comp ash_meas) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ]
  rfl

end Sample.Lineage

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
