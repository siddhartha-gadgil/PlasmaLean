/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductLiftApprox

/-! # The independent three-coordinate extension of the physical history space -/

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
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

abbrev Enlarged := Book × WienerTriple

abbrev enlargedLaw (P : Measure Book) : Measure Enlarged := P.prod tripleLaw

def enlargedPast := jointPast available triplePast

def original (X : I → Book → ℝ) := liftLeft WienerTriple X

def auxiliary (j : Fin 3) := liftRight Book (brownian j)

def enlargedRate (g : Marked → ℝ) (z : Enlarged × ℝ) := activeRate g (z.1.1,z.2)

def activeProjector (κ : ℝ) (j k : Fin 3) := enlargedRate (tangentMatrix κ j k)

/-- Missing covariance on the whole laboratory time axis. It is the
normal projector on scattering phases, and the identity before creation,
after removal, and at vanishing angular noise. -/
def missing (κ : ℝ) (j k : Fin 3) (z : Enlarged × ℝ) :=
  (if j = k then 1 else 0) - activeProjector κ j k z

theorem auxiliary_bracket (P : Measure Book) [IsFiniteMeasure P] (j k : Fin 3) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (auxiliary j) (auxiliary k)
      (fun _ => if j = k then 1 else 0) :=
  (brownian_identity j k).lift_right available

theorem auxiliary_orthogonal [IsFiniteMeasure P] {X : I → Book → ℝ}
    (a : SquareMartingale available P X) (j : Fin 3) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (auxiliary j) (original X) 0 :=
  (independent_covariance a (brownian_martingale j)).flip

theorem Ledger.original_bracket (p : Ledger D y i univ P Q)
    {X Y : I → Book → ℝ} {f : Marked → ℝ}
    (a : Covariation p.physicalTime available X Y f) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (original X) (original Y)
      (enlargedRate f) := by
  have := p.finite
  exact (p.active_covariation a).lift_left triplePast

theorem enlarged_projection (P : Measure Book) :
    (enlargedLaw P).map Prod.fst = P :=
  Measure.fst_prod

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
