/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyMeter

/-! # Physical trajectory equations and branch laws on the same sample -/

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

theorem family_past (ha : 0 < a) :
    Inherited (pow_pos ha 2) (DiluteMaxwell.electric a w.run) (DiluteMaxwell.magnetic a w.run)
      (fun r => (α 4 / r^3)/(a^2)) (conversion d.a.p w.run.cells) (s.law.map Descendants.family) := by
  rw [law,(s.children.physical_family _).map_eq]
  exact s.prior.physical_equations s.begun w.plan.labels.cuts.reg_E (pow_pos ha 2)

theorem realization (ha : 0 < a) :
    ∀ᵐ z ∂s.law, Descendants.Realized z ∧
      Restart.Dilated.Motion (a^2) w.plan.E 3 (s.tracks.aSystem.u 3).R
        (DiluteMaxwell.electric a w.run) (fast z) := by
  have v := Restart.Dilated.motion s.begun (pow_pos ha 2)
  rw [s.tracks.fields.1] at v
  have e : ∀ᵐ z ∂s.law, Descendants.Realized z := s.children.physical_ae (a^2)
    (s.children.realized s.begun w.plan.labels.cuts.reg_E (Distributed.cells w.run))
  exact e.and ((s.children.physical_fast s.begun _).quasiMeasurePreserving.ae v)

theorem mark_prefix (ha : 0 < a) {k t : ℝ} (hk : k ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Duration (a^2)) :
    s.law.real (labMark (a^2) ⁻¹' Joint.window (Ioc 0 t) (region (a^2) (w.plan.U k))) =
      (clock (a^2) (PulseEvents.count (w.observer.history w.run) k)).total t := by
  rw [← s.count_prefix ha hk ht]
  apply measureReal_congr
  filter_upwards [(s.children.physical_family (a^2)).quasiMeasurePreserving.ae
    (s.prior.injection (a^2))] with z h
  change (labMark (a^2) z ∈ Joint.window _ _) ↔
    ((inlet (a^2) (fast z)).1 ∈ Ioc 0 t ∧ (inlet (a^2) (fast z)).2.1 ∈ _)
  change inlet (a^2) (fast z) = _ at h
  rw [h]
  rfl

theorem conversion_marks (ha : 0 < a) :
    (s.law.restrict (finished (a^2))).map (outlet (a^2) ∘ fast) =
      Kinetic.weight (physicalStock (a^2) w.plan.E s.tracks.aSystem 3)
        (Restart.Dilated.hazard (a^2) (conversion d.a.p w.run.cells)) := by
  rw [law,finished,← Measure.map_map (outlet_meas _) fast_meas,
    ← Measure.restrict_map fast_meas (Restart.Dilated.converted_meas _),
    (s.children.physical_fast s.begun _).map_eq]
  exact outlet_density s.begun (pow_pos ha 2)

theorem active (ha : 0 < a) {t : ℝ} (ht : t ∈ Duration (a^2)) :
    (s.law.restrict (fast ⁻¹' living (a^2) t)).map (fun z => phaseAt (a^2) (fast z) t) =
      liveSample (a^2) w.plan.E s.tracks.aSystem 3 t := by
  rw [law,show (fun z => phaseAt (a^2) (fast z) t) =
    (fun z => phaseAt (a^2) z t) ∘ fast from rfl,
    ← Measure.map_map (phase_meas _ _) fast_meas,← Measure.restrict_map fast_meas (living_meas _ _),
    (s.children.physical_fast s.begun _).map_eq]
  exact active_density s.begun (pow_pos ha 2) ht

end Sample.Lineage

end Dilute

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
