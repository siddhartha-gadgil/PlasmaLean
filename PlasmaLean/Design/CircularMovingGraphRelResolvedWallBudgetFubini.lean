/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetEntries

/-! # Occupation time is the integral of the active population -/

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
namespace WallBudget
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

/-- Marginal at a fixed time, before any regularity of paths is used. -/
theorem sample_real (D : Set Space) (s : SI.System W) (i : Fin 4) (t : ℝ) :
    (Gross.Tree.Kinetic.sample D s i t).real univ =
      ∫ z, Gross.Tree.Kinetic.plasma s i (t,z) ∂Gross.Tree.phaseBox D s i := by
  rw [Measure.real,Gross.Tree.Kinetic.sample,Measure.map_apply measurable_prodMk_left
    MeasurableSet.univ,preimage_univ,Gross.Tree.phaseStock,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Gross.Tree.density_nonneg D s i (h:=1) contDiff_const (fun _ => zero_le_one) t)
    (Gross.Tree.density_meas s i (h:=1) contDiff_const t).aestronglyMeasurable).symm

theorem samples (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    IntegrableOn (fun t => (Gross.Tree.Kinetic.sample D s i t).real univ) (Ioc 0 10) := by
  have := phase_finite d s i
  simp_rw [sample_real]
  exact (plasma_int d s i 0 10).integral_prod_left

theorem occupation (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    (occupied D s i 0 10).real univ =
      ∫ t in Ioc (0:ℝ) 10, (Gross.Tree.Kinetic.sample D s i t).real univ := by
  have := phase_finite d s i
  have f := (occupied_identity d s i 0 10 (fun _ => 1)).2
  simp only [integral_const,smul_eq_mul,mul_one] at f
  simp_rw [sample_real]
  exact f.trans (integral_prod _ (plasma_int d s i 0 10))

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
