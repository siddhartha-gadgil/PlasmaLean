/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupySlice

/-! # Physical occupation on spacetime rectangles -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

/-- Exact SI normalization on arbitrary measurable spacetime rectangles in the pulse. -/
theorem read (r : Physical d L hi α K) (o : Cuts.Regular D) (i : Fin 4)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (ad : A ⊆ D)
    {T : Set ℝ} (mt : MeasurableSet T) (ts : T ⊆ Ioc (0:ℝ) 10) :
    IntegrableOn (normalized r i A B) T ∧
      (occupied D r.system i 0 10).real {s | s.1 ∈ T ∧ s.2.1 ∈ A ∧ s.2.2 ∈ B} =
        ∫ t in T, normalized r i A B t := by
  have := phase_finite o r.system i
  have := occupied_finite o r.system i 0 10
  let U := T ×ˢ (A ×ˢ B)
  have e : MeasurableSet U := mt.prod (ha.prod hb)
  have p := (occupied_identity o r.system i 0 10 (fun _ => 1)).1.mp (integrable_const _)
  simp only [mul_one] at p
  have q := p.integrableOn (s:=U)
  unfold IntegrableOn U at q
  rw [Gross.Tree.Kinetic.box,← Measure.prod_restrict,Measure.restrict_restrict mt,
    inter_eq_left.mpr ts] at q
  have h := q.integral_prod_left
  have l := q.prod_right_ae
  constructor
  · refine h.congr ?_
    filter_upwards [l] with t k
    exact phase r i t ha hb ad k
  change (occupied D r.system i 0 10).real U = _
  rw [← integral_indicator_one e,(occupied_identity o r.system i 0 10 _).2]
  simp only [← indicator_mul_right,Pi.one_apply,mul_one,integral_indicator e]
  rw [Gross.Tree.Kinetic.box,show U = T ×ˢ (A ×ˢ B) from rfl,
    ← Measure.prod_restrict,Measure.restrict_restrict mt,inter_eq_left.mpr ts,integral_prod _ q]
  apply integral_congr_ae
  filter_upwards [l] with t k
  exact phase r i t ha hb ad k

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
