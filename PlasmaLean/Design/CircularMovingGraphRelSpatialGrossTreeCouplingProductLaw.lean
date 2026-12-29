/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductIntegral

/-! # A weak stochastic momentum equation with a continuous identity-covariance driver -/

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

/-- Joint realization on the canonical product extension. The first
coordinate has the original measured law. Arrival, removal, and chamber
observations are read from this coordinate. The enlarged filtration
includes the independent Wiener observations up to the current time. -/
structure Driven (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book)
    (B : Fin 3 → I → Enlarged → ℝ) : Prop extends Represented D y i P where
  projection : (enlargedLaw P).map Prod.fst = P
  driver : ∀ j k : Fin 3, Covariation (labClock (enlargedLaw P)) enlargedPast
    (B j) (B k) (isotropic j k)
  integral : ∀ j : Fin 3, SquareRow (labClock (enlargedLaw P)) enlargedPast B
    (extendedSigma y i j) (original (noise y i j))
  equation_on_product : ∀ᵐ z ∂enlargedLaw P, Motion y i z.1 ∧
    IntegrableOn (pathDrift y i z.1) (lived z.1) ∧
    ∀ v w : I, v ≤ w →
      particleMomentum z.1 w.val - particleMomentum z.1 v.val =
        (∫ t in Ioc v.val w.val ∩ lived z.1, pathDrift y i z.1 t) +
          (pathNoise y i w z.1 - pathNoise y i v z.1)

theorem TangentialDriver.driven {p : Ledger D y i univ P Q}
    {T : Fin 3 → I → Book → ℝ} (d : TangentialDriver p κ T)
    (h : Represented D y i P) : ∃ B, Driven D y i P B := by
  choose U e using p.fill_exists κ
  refine ⟨filled T U,h,enlarged_projection P,d.complete e,d.full_recovery e,?_⟩
  exact Measure.quasiMeasurePreserving_fst.ae (h.motion.and h.momentum)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
