/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryProbe

/-! # Integration with an interior derivative estimate -/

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

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


namespace Inventory

/-- The derivative need not have continuous endpoint values. A pointwise
approximation by integrable power already implies the required integrability. -/
theorem stored {t : ℝ} {E V D : ℝ → ℝ}
    (l : s ≤ t) (c : ContinuousOn E (Icc s t))
    (a : ContinuousOn V (Ioo s t)) (z : ∀ r ∈ Ioo s t, HasDerivAt E (V r) r)
    (d : IntervalIntegrable D volume s t)
    (p : ∀ r ∈ Ioo s t, |D r - V r| ≤ η) :
    E t - E s ≤ (∫ u in s..t, D u) + (t-s)*η := by
  have i : IntervalIntegrable V volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le l] at d ⊢
    have j : IntegrableOn (fun _ => η) (Ioo s t) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    apply (d.norm.add j).mono' (a.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u h
    change ‖V u‖ ≤ ‖D u‖ + η
    exact (norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add_right (by rw [Real.norm_eq_abs,abs_sub_comm]; exact p u h) _)
  have j := intervalIntegral.integral_mono_on_of_le_Ioo l (i.sub d)
    (intervalIntegrable_const (c:=η)) (fun u h => by
      simpa only [Pi.sub_apply] using (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (p u h)))
  rw [intervalIntegral.integral_sub i d,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l c z i] at j
  linarith only [j]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
