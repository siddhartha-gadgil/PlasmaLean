/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatIsoperimetric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCapacity

/-! # A shape-independent obstruction to a small device -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open CrossingSize
namespace Measurement
variable (r : Measurement d)


variable (h : d.Preserved y r.cells)
include h

/-- A positive-volume protected cell with bounded gross electron passage.
The estimate makes no assumption about the aspect ratio or topology. -/
theorem volume_obstruction (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (p : r.ElectronCap X A frac)
    (a : 0 < volume.real A) (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell) :
    36 * Real.pi * 356753025.02 ^ 3 ≤ frac ^ 3 * volume.real A := by
  have w := r.volume_floor h f c ma j p
  have n : 0 ≤ Gross.area X := integral_nonneg fun _ => norm_nonneg _
  have g := pow_le_pow_left₀ (mul_nonneg (by norm_num) n) w 3
  have z := mul_le_mul_of_nonneg_right (Shape.isoperimetric c k m)
    (by norm_num : (0:ℝ) ≤ 356753025.02 ^ 3)
  rw [mul_pow,mul_pow] at g
  apply (mul_le_mul_iff_of_pos_right (pow_pos a 2)).mp
  linarith only [g,z]

/-- Specialization to one percent. The volume unit is cubic metres. -/
theorem cell_size (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (p : r.ElectronCap X A 0.01)
    (a : 0 < volume.real A) (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell) :
    5.132 * 10 ^ 33 < volume.real A := by
  linarith only [r.volume_obstruction h f c ma j p a k m,Real.pi_gt_d2]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
