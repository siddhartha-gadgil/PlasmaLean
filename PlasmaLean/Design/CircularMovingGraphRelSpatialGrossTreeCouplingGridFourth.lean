/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLater

/-! # Fourth powers of kinetic increments and the diffusion test -/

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

/-- The fourth-power generator vanishes to second order at the initial
state. This local diffusion property rules out persistent jumps. -/
def fourthRate (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) (x z : State) :=
  4 * (u.1 z - u.1 x)^3 * u.2.1 z +
    12 * (u.1 z - u.1 x)^2 * Transition.Jet.bracket (frequency y i) u u z

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

open Polynomial in
/-- Applying the full angular chain rule to the centered fourth power
gives a conditioned identity on every subsequent window. -/
theorem fourth (j : u ∈ tests y i) :
    LaterMoment P Q (fun x z => (u.1 z - u.1 x)^4) (fourthRate y i u) := by
  have h := (p.regularity j).1
  have v := p.later ((closed y i).chain j (Polynomial.X^4)) (continuous_const (y:=(1:ℝ)))
  have w := p.later ((closed y i).chain j (Polynomial.X^3))
    (show Continuous (fun x => -4 * u.1 x) from continuous_const.mul h)
  have k := p.later ((closed y i).chain j (Polynomial.X^2))
    (show Continuous (fun x => 6 * u.1 x ^ 2) from continuous_const.mul (h.pow 2))
  have l := p.later j (show Continuous (fun x => -4 * u.1 x ^ 3)
    from continuous_const.mul (h.pow 3))
  have m := p.later (closed y i).one (h.pow 4)
  apply ((((v.add w).add k).add l).add m).congr
  · intro x z
    simp [Transition.Jet.compose,Transition.Jet.constant]
    ring
  intro x z
  norm_num [fourthRate,Transition.Jet.compose,Transition.Jet.constant,
    derivative_X_pow,derivative_mul]
  ring

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
