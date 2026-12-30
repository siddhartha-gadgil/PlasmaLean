/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableBudget

/-! # Magnetic contact under finite-device electric and magnetic field budgets -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Orbit.Magnetic
open Gross.Tree.Kinetic
variable {W D A U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B}
    {ℓ r P V : ℝ} {s : Gross.Tree.Kinetic.State} {R : Measure Book}

open Occupation.Variable MeteredRun
variable {T : Set Space} {K L J N : ℝ}

def budgetCost (k : Collar B) (ℓ : ℝ) (D : Set Space) (y : SI.System W)
    (i : Fin 4) (V r K L J N : ℝ) :=
  (5 * k.A / (2*r)) * Real.sqrt (10 * speedFactor V * energyBudget K L J) *
    Real.sqrt (N * total D y (shell k ℓ r) i 0)

theorem shell_speed (n : Window k i ℓ P r) (v : Speed i P V)
    (p : s ∈ zoneCap k ℓ P) (a : s.2.1 ∈ shell k ℓ r) :
    ‖SI.speed i s.2.2‖ ≤ V :=
  v _ (p (k.strip_subset (half_lt_self k.positive) (n.near a)))

/-- The terms K,L control changes from launch. J independently
controls the initial magnetic discrepancy on the shell. The factor
N bounds number density, and the remaining particle-seconds are taken
from the actual phase law. -/
theorem moving_budget (reg : Cuts.Regular D) (s : Smooth k)
    (c : IsCompact (closure k.Ω)) (u : U ⊆ k.sheet)
    (g : Gross.Tree.Kinetic.Process D y i R) (l : 0 < ℓ) (p : 0 ≤ P)
    (d : 0 ≤ V) (v : Speed i P V) (n : Window k i ℓ P r)
    (q : ∀ᵐ t ∂occupied D y i 0 10, 0 ≤ frequency y i t)
    (b : ∀ᵐ t ∂incoming D y i 0 10, t ∈ zoneCap k ℓ P)
    (o : ∀ᵐ t ∂occupied D y i 0 10, t ∈ zoneCap k ℓ P)
    (sub : shell k ℓ r ∩ D ⊆ T)
    (zero : y.E 0 = 0)
    (h : ∀ t ∈ I, SquareBound T ℓ K (y.E t - y.E 0))
    (j : ∀ t ∈ I, SquareBound T ℓ L (y.B t - y.B 0))
    (a : SquareBound (shell k ℓ r ∩ D) ℓ J (y.B 0 - reference B ℓ (shell k ℓ r)))
    (w : ∀ᵐ z ∂Occupation.Variable.slab D (shell k ℓ r), number y i z ≤ N) :
    R.real (reaching U ℓ) ≤ R.real (arriving (shell k ℓ r)) +
      (motionCost k ℓ D y i P V r + budgetCost k ℓ D y i V r K L J N) := by
  refine (moving_local reg s c u g l p d v n q b o).trans <|
    add_le_add le_rfl <| add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (exposure_budget reg (shell_closed k ℓ r) l sub y i
    (shell_field n) zero h j a w (o.mono fun _ m => shell_speed n v m))
    (forceWeight_nonneg k l n.1)).trans_eq ?_
  have := n.1
  unfold budgetCost forceWeight
  field_simp

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
