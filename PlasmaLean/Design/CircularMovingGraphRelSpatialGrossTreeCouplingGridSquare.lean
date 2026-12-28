/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridTest

/-! # Exact centered second moments of the SI generator -/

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

/-- Generator of the square of a change in test value. The second term
is the angular quadratic form evaluated at the marked phase. -/
def squareRate (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) (x z : State) :=
  2 * (u.1 z - u.1 x) * u.2.1 z + 2 * Transition.Jet.bracket (frequency y i) u u z

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Polarization at the measured initial phase gives the centered square
of every scalar kinetic test, with its exact drift and angular variation. -/
theorem square (j : u ∈ tests y i) :
    Moment P Q (fun x z => (u.1 z - u.1 x)^2) (squareRate y i u) := by
  have h := (p.regularity j).1
  have v := p.test ((closed y i).mul _ j _ j) (continuous_const (y:=(1 : ℝ)))
  have w := p.test j (show Continuous (fun x => -2 * u.1 x) from continuous_const.mul h)
  have k := p.test (closed y i).one (h.pow 2)
  apply ((v.add w).add k).congr
  · intro x z
    simp only [Transition.Jet.product,Transition.Jet.constant,Pi.pow_apply]
    ring
  intro x z
  simp only [squareRate,Transition.Jet.product,Transition.Jet.constant,Pi.zero_apply]
  ring

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
