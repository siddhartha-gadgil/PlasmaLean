/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailHigh

/-! # High momentum counts at snapshots and over the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

theorem slices_le (d : Cuts.Regular D) {f : Gross.Tree.Kinetic.State → ℝ} {M : ℝ}
    (m : Measurable f) (j : Integrable f (occupied D s i 0 10))
    (h : ∀ t ∈ I, (∫ x, f x ∂Gross.Tree.Kinetic.sample D s i t) ≤ M) :
    (∫ x, f x ∂occupied D s i 0 10) ≤ 10*M := by
  obtain ⟨k,e⟩ := Process.slices d s i m j
  rw [e]
  refine (integral_mono_ae k (integrable_const M) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h t (Ioc_subset_Icc_self ht)
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num

theorem high_slice (p : Process D s i P) (u : ℝ) {t : ℝ} (ht : t ∈ I) :
    (Gross.Tree.Kinetic.sample D s i t).real (large u) ≤ P.real (high u) := by
  have := p.finite
  have tm : Measurable (fun z => travel z t) :=
    Gross.Tree.Kinetic.recovered_meas.comp measurable_prodMk_right
  rw [← p.active t ht,Measure.real,Measure.map_apply tm (large_meas _),
    Measure.restrict_apply (tm (large_meas _))]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  intro z h
  exact ⟨t,h.2,le_of_lt h.1⟩

theorem high_time (d : Cuts.Regular D) (p : Process D s i P) (u : ℝ) :
    (occupied D s i 0 10).real (large u) ≤ 10 * P.real (high u) := by
  have := occupied_finite d s i 0 10
  rw [← integral_indicator_one (large_meas u)]
  refine slices_le d (measurable_one.indicator (large_meas _))
    ((integrable_const (1:ℝ)).indicator (large_meas u)) ?_
  intro t ht
  rw [integral_indicator_one (large_meas u)]
  exact high_slice p u ht

theorem large_occupation (d : Cuts.Regular D) (p : Dynamics D s i P) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    (occupied D s i 0 10).real (large (u+b)) ≤
      10 * ((incoming D s i 0 10).real (large u) + expenditure D s i / b^2) :=
  (high_time d p.toProcess _).trans (mul_le_mul_of_nonneg_left (high_le d p u hb) (by norm_num))

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
