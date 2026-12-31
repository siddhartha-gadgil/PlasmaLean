/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelMeter

/-! # The rate cap from the two local fuel densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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



variable {N : ℝ} {P : Parameters} {T : ℝ} {U V : Cell}

/-- Ceiling for the event rate before the charged approximation error. -/
def pairCeiling (N : ℝ) := 0.169 * (N/2)^2

theorem fuel_gap (p : 0 ≤ N) (a : 0 ≤ rawCount U 1) (b : rawCount U 1 ≤ 4)
    (x : rawCount V 0 ≤ N/2) (y : rawCount V 1 ≤ N/2) :
    rawCount U 0 * rawCount U 1 ≤
      (N/2)^2 + 4 * |rawCount U 0 - rawCount V 0| + N/2 * |rawCount U 1 - rawCount V 1| := by
  have l := mul_le_mul_of_nonneg_right (show rawCount U 0 ≤ N/2 + |rawCount U 0 - rawCount V 0|
    from by linarith only [x,le_abs_self (rawCount U 0 - rawCount V 0)]) a
  have m := mul_le_mul_of_nonneg_left b (abs_nonneg (rawCount U 0 - rawCount V 0))
  have n := mul_le_mul_of_nonneg_left (show rawCount U 1 ≤ N/2 + |rawCount U 1 - rawCount V 1|
    from by linarith only [y,le_abs_self (rawCount U 1 - rawCount V 1)]) (div_nonneg p (by norm_num : (0:ℝ) ≤ 2))
  linarith only [l,m,n]

theorem bounded_event (a : Calibrated) (h : Packed P T L U) (q : P.q = 0.01)
    (p : 0 ≤ N) (x : rawCount V 0 ≤ N/2) (y : rawCount V 1 ≤ N/2) :
    Operation.events a P U ≤ pairCeiling N +
      0.676 * |rawCount U 0 - rawCount V 0| + (0.0845*N) * |rawCount U 1 - rawCount V 1| := by
  rw [Operation.events,pairCeiling]
  by_cases u : rawGate a U = 0
  · rw [u,zero_mul]
    positivity
  obtain ⟨g,j⟩ := ((Operation.witness h.nonneg L).theta a).bound 0 U
  rw [(Operation.cover h).gate] at g j
  have r := Inventory.raw_event_le h.box P
  have k := (mul_le_mul_of_nonneg_left r g).trans (mul_le_of_le_one_left
    (mul_nonneg P.nonneg.1 (mul_nonneg (Inventory.count_nonneg h.box 0)
      (Inventory.count_nonneg h.box 1))) j)
  rw [Parameters.K,q,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.01)] at k
  have l := fuel_gap p (Inventory.count_nonneg h.box 1)
    (WallBirth.gate_count a h u 1 (by norm_num)) x y
  linarith only [k,l]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
