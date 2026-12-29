/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovRecord
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Drift and rotating columns for the Cartesian momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}

open Rel.Mild.Column.Change.Harmonic

theorem proj_linear (j : Fin 3) :
    ⇑(EuclideanSpace.proj (𝕜:=ℝ) j) =
      linear (EuclideanSpace.single j (1:ℝ)) := by
  ext q
  simp [linear]

/-- Itô drift in Cartesian momentum. The angular generator acts
as minus twice the frequency on the first spherical harmonics. -/
def angularDrift (y : SI.System W) (i : Fin 4) (x : State) :=
  lorentz y i x - (2 * frequency y i x) • x.2.2

theorem momentum_ito (y : SI.System W) (i : Fin 4) (j : Fin 3) (x : State) :
    (momentumJet y i j).2.1 x = angularDrift y i x j := by
  rw [momentum_drift,proj_linear,linear_lap]
  simp [angularDrift,frequency]
  ring

theorem momentum_rot (y : SI.System W) (i : Fin 4) (j : Fin 3) (x : State) (l : Fin 3) :
    (momentumJet y i j).2.2 x l = axisVelocity l x.2.2 j := by
  change (1:ℝ) * 1 * Rel.Mild.Column.Change.rot l (EuclideanSpace.proj (𝕜:=ℝ) j) x.2.2 = _
  rw [proj_linear,linear_rot]
  simp

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
