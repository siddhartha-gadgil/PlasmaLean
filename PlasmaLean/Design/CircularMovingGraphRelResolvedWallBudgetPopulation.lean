/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetFubini
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetSlices

/-! # Electron residence controls the total number of thermal starts -/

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

theorem residence (d : Cuts.Regular D) (p : Process D s i P) :
    (occupied D s i 0 10).real univ ≤ 10 * (incoming D s i 0 10).real univ := by
  rw [occupation d]
  refine (integral_mono_ae (samples d s i) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t h =>
      sample_bound d p (Ioc_subset_Icc_self h)))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
  norm_num

theorem electron_time (b : WallBirth.Balance s) (d : Cuts.Regular D)
    (p : Process D s 2 P) :
    (occupied D s 2 0 10).real univ =
      10 * (Gross.Tree.Kinetic.sample D s 2 0).real univ := by
  rw [occupation d]
  have eq : (fun t => (Gross.Tree.Kinetic.sample D s 2 t).real univ)
      =ᵐ[volume.restrict (Ioc (0:ℝ) 10)]
        fun _ => (Gross.Tree.Kinetic.sample D s 2 0).real univ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [Measure.real,electron_slice b d p (Ioc_subset_Icc_self h)]
    rfl
  rw [integral_congr_ae eq,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
  norm_num

theorem population {K : ℝ} (h : WallBirth.Inheritance s K) (b : WallBirth.Balance s)
    (d : Cuts.Regular D) (p : Process D s 2 P) (i : Fin 4) (k : 0 ≤ K) :
    (incoming D s i 0 10).real univ ≤ (Gross.Tree.Kinetic.sample D s i 0).real univ +
      K * (10 * (Gross.Tree.Kinetic.sample D s 2 0).real univ) := by
  rw [entries d,← electron_time b d p]
  exact add_le_add_right (created_bound h d i k) _

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
