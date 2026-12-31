/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingIntegrated
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathMagnitude

/-! # Electric action controls momentum excursions on each lifetime -/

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

/-- Squared electric acceleration in SI momentum units. -/
def rate (s : SI.System W) (i : Fin 4) (x : Gross.Tree.Kinetic.State) :=
  ‖electricForce s i x.1 x.2.1‖^2

/-- Acceleration expenditure times the ten-second time horizon. -/
def action (s : SI.System W) (i : Fin 4) (z : Book) :=
  10 * ∫ t in lived z, rate s i (travel z t)

theorem rate_meas (s : SI.System W) (i : Fin 4) : Measurable (rate s i) :=
  (electricForce_meas s i).norm.pow_const 2

theorem rate_bound (s : SI.System W) (i : Fin 4) (x : Gross.Tree.Kinetic.State) :
    ‖rate s i x‖ ≤ (s.u i).M^2 := by
  rw [rate,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (electricForce_bound _ _ _ _) _

theorem rate_int (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    Integrable (rate s i) (occupied D s i 0 10) := by
  have := occupied_finite d s i 0 10
  exact Integrable.of_bound (rate_meas s i).aestronglyMeasurable _
    (ae_of_all _ (rate_bound s i))

theorem action_nonneg (s : SI.System W) (i : Fin 4) (z : Book) : 0 ≤ action s i z :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem action_int (d : Cuts.Regular D) (h : Process D s i P) : Integrable (action s i) P := by
  have m := (h.integrable _ (rate_meas s i) (rate_int d s i)).2
  simp only [rate,Real.norm_of_nonneg (sq_nonneg _)] at m
  exact m.const_mul _

/-- Cauchy--Schwarz on the lifetime, allowing the first and last time to agree. -/
theorem action_cost (s : SI.System W) (i : Fin 4) (z : Book) (sub : lived z ⊆ Ioc (0:ℝ) 10) :
    (∫ t in lived z, ‖electricForce s i (travel z t).1 (travel z t).2.1‖)^2 ≤
      action s i z := by
  let μ := volume.restrict (lived z)
  let f := fun t => ‖electricForce s i (travel z t).1 (travel z t).2.1‖
  have : IsFiniteMeasure μ := by unfold μ lived; infer_instance
  have int : Integrable f μ := Integrable.of_bound
    ((electricForce_meas s i).comp (travel_meas z)).norm.aestronglyMeasurable (s.u i).M
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (electricForce_bound _ _ _ _))
  have j : Integrable (fun t => f t ^ 2) μ := Integrable.of_bound
    ((rate_meas s i).comp (travel_meas z)).aestronglyMeasurable _
    (ae_of_all _ fun _ => rate_bound _ _ _)
  have m : μ.real univ ≤ 10 := by
    rw [Measure.real,Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono sub)).trans (by
      rw [Real.volume_Ioc];norm_num)
  let a := ∫ t, f t ∂μ
  have k := integral_mono (int.const_mul (20*a))
    ((j.const_mul 100).add (integrable_const (a^2)))
    (fun t => show 20*a*f t ≤ 100*f t^2+a^2 by nlinarith [sq_nonneg (10*f t-a)])
  simp only [Pi.add_apply,integral_const_mul,integral_add (j.const_mul 100) (integrable_const (a^2)),
    integral_const,smul_eq_mul] at k
  change a^2 ≤ 10 * ∫ t, f t^2 ∂μ
  change 20*a*a ≤ _ at k
  nlinarith only [k,mul_le_mul_of_nonneg_right m (sq_nonneg a)]

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
