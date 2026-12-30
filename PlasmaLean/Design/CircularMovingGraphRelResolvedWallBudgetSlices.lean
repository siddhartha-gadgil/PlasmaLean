/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetEntries

/-! # The electron sample mass is exactly constant -/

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

theorem sample_bound (d : Cuts.Regular D) (p : Process D s i P)
    {t : ℝ} (u : t ∈ I) :
    (Gross.Tree.Kinetic.sample D s i t).real univ ≤
      (incoming D s i 0 10).real univ := by
  have := incoming_finite d s i 0 10
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← occupied_slice p u,Gross.Tree.Kinetic.snapshot,add_apply]
  exact le_self_add

theorem passive_electron (b : WallBirth.Balance s) (d : Cuts.Regular D)
    {t : ℝ} (u : t ∈ I) : passive D s 2 t t univ = created D s 2 univ := by
  have h := b.transfer (G:=fun _ => 1) d 0 t measurable_const
  simp only [lintegral_const,one_mul] at h
  rw [passive,created,weight_cut d s 2 (signed s 2) u.1 u.2,
    add_apply,add_apply,h,add_comm]

theorem electron_slice (b : WallBirth.Balance s) (d : Cuts.Regular D)
    (p : Process D s 2 P) {t : ℝ} (u : t ∈ I) :
    Gross.Tree.Kinetic.sample D s 2 t univ = Gross.Tree.Kinetic.sample D s 2 0 univ := by
  have := created_finite d s 2
  have j := occupied_slice p u
  change (_ + passive D s 2 t t) univ = (_ + created D s 2) univ at j
  rw [add_apply,add_apply,passive_electron b d u] at j
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp j

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
