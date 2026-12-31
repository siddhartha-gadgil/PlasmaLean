/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeSquare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailSlices

/-! # Actual momentum of all thermal entries independent of the kinetic chamber -/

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

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

namespace Physical
variable (r : Physical d L hi α K)

open WallTail

theorem start (i : Fin 4) :
    ∀ᵐ a, ∀ᵐ p, WallTail.radius i < ‖p‖ → r.cells 0 a (i.castSucc.castSucc,p) = 0 := by
  filter_upwards [d.origin_at_zero r.traces] with z h
  rw [← h]
  filter_upwards [species_ae (d.origin_ae z) i.castSucc.castSucc] with p l
  intro gt
  refine l.trans ?_
  apply profile_off x i _ _ _ _ _ gt
  rw [scale_eq]
  exact cold_range (Mollifier.range d.width _ z)

theorem launch_entry (D : Set Space) (i : Fin 4) :
    Gross.Tree.Kinetic.sample D r.system i 0 (large (WallTail.radius i)) = 0 := by
  let m := large_meas (WallTail.radius i)
  have k : QuasiMeasurePreserving (fun z : Space => SI.light⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  rw [← lintegral_indicator_one m,Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_of_ae (k.ae (r.start i))] with x e
  have a : ∀ᵐ p ∂SI.phase (r.system.u i) 0 x, ‖p‖ ≤ WallTail.radius i :=
    WallTail.slice_bound (r.thermal.density i 0 x) (e.mono fun _ j h => (j h).le)
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  exact a.mono fun _ t => indicator_of_notMem (not_lt_of_ge t) _

theorem created_entry (D : Set Space) (i : Fin 4) :
    created D r.system i (large (WallTail.radius i)) = 0 := by
  rw [created_apply _ _ _ (large_meas _)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards with t
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards with x
  have a : ∀ᵐ p ∂sourceSlice (r.system.u i) t x, ‖p‖ ≤ WallTail.radius i :=
    WallTail.slice_bound (r.thermal.source i t x)
      (production_support v.sharp (r.packed_cells.packed _ _) i)
  exact measure_mono_null (fun _ h => (not_le_of_gt h)) (ae_iff.mp a)

/-- Every incoming record, including resets, respects the smaller thermal cap. -/
theorem entry (D : Set Space) (i : Fin 4) :
    ∀ᵐ z ∂incoming D r.system i 0 10, ‖z.2.2‖ ≤ WallTail.radius i := by
  rw [ae_iff]
  refine measure_mono_null (t:=large (WallTail.radius i)) (fun _ h => lt_of_not_ge h) ?_
  change (Gross.Tree.Kinetic.sample D r.system i 0 + created D r.system i) _ = 0
  rw [add_apply,r.launch_entry,r.created_entry,add_zero]

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
