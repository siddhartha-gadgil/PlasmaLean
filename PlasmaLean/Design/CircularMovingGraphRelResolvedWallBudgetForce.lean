/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetFields
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetPopulation

/-! # An L²-only field budget for thermal active records -/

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

/-- Count of kinetic entries allowed by the initial inventories and birth price. -/
def allowance (D : Set Space) (s : SI.System W) (i : Fin 4) (K : ℝ) :=
  (Gross.Tree.Kinetic.sample D s i 0).real univ +
    K * (10 * (Gross.Tree.Kinetic.sample D s 2 0).real univ)

/-- SI force in keV/c per second, integrated against the active phase measure.
The two inputs are the spacetime field integral (twice energy divided by
permittivity) and an upper bound on volume number density. -/
theorem acceleration (d : Cuts.Regular D) (p : Process D s i P) {N : ℝ}
    (u : 0 ≤ N) (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    (∫ z, ‖lorentz s i z‖ ∂occupied D s i 0 10) ≤
      |Collar.coupling i| * Real.sqrt (2 * energy D s) *
        Real.sqrt (N * (10 * (incoming D s i 0 10).real univ)) :=
  (acceleration_occ d i n).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (residence d p) u)) (by positivity))

theorem budget {K N : ℝ} (d : Cuts.Regular D) (h : WallBirth.Inheritance s K)
    (b : WallBirth.Balance s) (k : 0 ≤ K) {R : Measure Book} (e : Process D s 2 R)
    (p : Process D s i P) (u : 0 ≤ N)
    (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    (incoming D s i 0 10).real univ ≤ allowance D s i K ∧
      (∫ z, ‖lorentz s i z‖ ∂occupied D s i 0 10) ≤
        |Collar.coupling i| * Real.sqrt (2 * energy D s) *
          Real.sqrt (N * (10 * allowance D s i K)) := by
  have a := population h b d e i k
  exact ⟨a,(acceleration d p u n).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left a (by norm_num)) u)) (by positivity))⟩

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
