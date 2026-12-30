/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitVacuum

/-! # Wall-contact budgets on the actual measured SI system -/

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

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W₀ : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W₀ S w Λ L F hi (fun i t => α i/t^3)}

theorem measured (r : Measurement d) (a : Cuts.Regular D)
    {R : Measure Book} (e : Process D r.system 2 R) (p : Process D r.system i P) :
    (incoming D r.system i 0 10).real univ ≤ allowance D r.system i (WallBirth.bound b.P) ∧
      (∫ z, ‖lorentz r.system i z‖ ∂occupied D r.system i 0 10) ≤
        |Collar.coupling i| * Real.sqrt (2 * energy D r.system) *
          Real.sqrt ((10^20 * phaseCap b.P b.N L) *
            (10 * allowance D r.system i (WallBirth.bound b.P))) := by
  have q := Magnetic.uniform_number r i
  exact budget a (WallBirth.inheritance r.thermal r.packed_cells)
    (WallBirth.balance r.thermal r.packed_cells) (WallBirth.bound_pos _).le e p
    ((Occupation.Variable.number_nonneg _ _ (0,0)).trans (q (0,0))) (ae_of_all _ q)

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
