/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueComparison

/-! # One finite integration region for all thermal measurements -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

def window (b : Family J x (Spatial.chargeUnit ε) M 10) (Λ : ℝ) :=
  closedBall (0 : Space) (Λ*b.R+10) ∪ scaledOuter v.v Λ

theorem window_finite (b : Family J x (Spatial.chargeUnit ε) M 10) (a : 0 < Λ) :
    volume (window b Λ) ≠ ⊤ :=
  (measure_union_lt_top measure_closedBall_lt_top (Sharp.outer_finite v a).lt_top).ne

theorem window_meas (b : Family J x (Spatial.chargeUnit ε) M 10) (Λ : ℝ) :
    MeasurableSet (window b Λ) :=
  measurableSet_closedBall.union (Sharp.outer_meas v Λ)

theorem trim_actual (r : Physical d L hi α K) (U : Set Space)
    (t : ℝ) (v₀ : G 0 = 0) :
    (∫ z in U, G (r.cells t z)) = ∫ z in U ∩ window b Λ, G (r.cells t z) := by
  have e : (window b Λ).indicator (fun z => G (r.cells t z)) = fun z => G (r.cells t z) := by
    funext z
    by_cases i : z ∈ window b Λ
    · exact indicator_of_mem i _
    rw [indicator_of_notMem i,r.traces.spatial t z (fun j => i (Or.inl j)),v₀]
  exact (congrArg (fun f => ∫ z in U, f z) e.symm).trans
    (setIntegral_indicator (window_meas b Λ))

theorem trim_reference (b : Family J x (Spatial.chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (U : Set Space) (t : ℝ) (v₀ : G 0 = 0) :
    (∫ z in U, G (sharpCells x y Λ t z)) =
      ∫ z in U ∩ window b Λ, G (sharpCells x y Λ t z) := by
  have e : (window b Λ).indicator (fun z => G (sharpCells x y Λ t z)) =
      fun z => G (sharpCells x y Λ t z) := by
    funext z
    by_cases i : z ∈ window b Λ
    · exact indicator_of_mem i _
    have o : z ∉ expand Λ (outsideRegion v) := fun a => i (Or.inr a)
    have a : z ∉ expand Λ (inside v) := fun k => o (v.v.dom.nested k)
    rw [indicator_of_notMem i,sharpCells,ite_eq_right a,ite_eq_right o,v₀]
  exact (congrArg (fun f => ∫ z in U, f z) e.symm).trans
    (setIntegral_indicator (window_meas b Λ))

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
