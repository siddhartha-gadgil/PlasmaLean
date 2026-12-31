/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaw

/-! # Pointwise SI force bound independent of every scattering choice -/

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

/-- A common bound from the fixed observation ceiling, including the
physical electric and magnetic conversion factors and particle charge. -/
def capForce (ε K : ℝ) (i : Fin 4) :=
  |Collar.coupling i| * (|electricUnit ε| * K + SI.light * (|magneticUnit ε| * K))

theorem capForce_nonneg (ε : ℝ) (k : 0 ≤ K) (i : Fin 4) : 0 ≤ capForce ε K i := by
  have := light_pos
  unfold capForce
  positivity

namespace Physical
variable (r : Physical d L hi α K)

theorem frequency (i : Fin 4) :
    WallDiffusion.Rate r.system i (α i.castSucc.castSucc) := by
  intro p _
  rw [r.rate_eq]

/-- The bound holds pointwise, hence also under every occupied measure. -/
theorem force_bound (i : Fin 4) (z : Gross.Tree.Kinetic.State) :
    ‖lorentz r.system i z‖ ≤ capForce ε K i := by
  change ‖(Collar.coupling i) • (r.system.E z.1 z.2.1 + cross (SI.speed i z.2.2)
    (r.system.B z.1 z.2.1))‖ ≤ _
  rw [capForce,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
    (r.sizeE _ _) ((norm_cross_le ..).trans (mul_le_mul (SI.speed_le _ _)
      (r.sizeB _ _) (norm_nonneg _) light_pos.le)))) (abs_nonneg _)

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
