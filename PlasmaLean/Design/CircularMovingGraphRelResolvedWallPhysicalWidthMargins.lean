/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthRegions

/-! # The heat and gain tests depend only on the reference width -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

/-- Both sufficient tests, computed before choosing a physical length. -/
def Margins (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (r : ℝ) :=
  16.398 * (50 * electrons J x S r) < 17589 * regularYield x y W ∧
  0.00004 * electrons J x S r + collarBill v W < 0.0111 * regularStock v W

theorem margins (d : Loaded b W S w Λ) (y : Zone v.a c 0.9) (m : MeasurableSet W) :
    Surplus d y ∧ WeightedReserve d ↔ Margins J x y W S (w/Λ) := by
  have p := pow_pos d.length 3
  obtain ⟨a,h⟩ := normalize x y d.length m
  rw [Surplus,WeightedReserve,inventory J x S ε d.width d.length,a,h,Margins]
  constructor
  · rintro ⟨e,f⟩
    constructor <;> apply (mul_lt_mul_iff_right₀ p).mp <;> linarith only [e,f]
  rintro ⟨e,f⟩
  constructor <;> linarith only [mul_lt_mul_of_pos_left e p,mul_lt_mul_of_pos_left f p]

theorem tests (d : Loaded b W S w (w / r)) (p : 0 < r)
    (y : Zone v.a c 0.9) (m : MeasurableSet W) :
    Surplus d y ∧ WeightedReserve d ↔ Margins J x y W S r := by
  rw [margins d y m,show w / (w / r) = r by have := d.width; field_simp]

/-- Invariance includes the smallest admissible width. -/
theorem same_tests (d : Loaded b W S w (w / r)) (d' : Loaded b W S s (s / r))
    (p : 0 < r) (y : Zone v.a c 0.9) (m : MeasurableSet W) :
    (Surplus d y ∧ WeightedReserve d) ↔ (Surplus d' y ∧ WeightedReserve d') := by
  rw [tests d p y m,tests d' p y m]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
