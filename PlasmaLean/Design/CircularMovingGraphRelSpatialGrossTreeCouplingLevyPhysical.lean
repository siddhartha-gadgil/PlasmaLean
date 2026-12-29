/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyVector

/-! # A weak Itô realization with a genuine standard three-dimensional Brownian driver -/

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

/-- Weak Itô realization of a measured species on the pulse. In addition
to the transport, reaction, work, martingale, covariance, and stochastic
integral identities, the driver has independent centered Gaussian
increments relative to the complete enlarged history. All laws are
finite measures, so this statement also includes a zero population. -/
structure WeakSDE (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book)
    (B : Fin 3 → I → Enlarged → ℝ) : Prop extends Driven D y i P B where
  gaussian : ∀ v w : I, ∀ e : v ≤ w, ∀ E : Set Enlarged,
    MeasurableSet[enlargedPast v] E →
    ((enlargedLaw P).restrict E).map (Levy.increment B v w) =
      enlargedLaw P E • Levy.normal e

theorem Driven.weak_sde {B : Fin 3 → I → Enlarged → ℝ} (d : Driven D y i P B) :
    WeakSDE D y i P B := by
  have := d.finite
  have h : Levy.Standard (enlargedLaw P) enlargedPast B := d.driver
  exact ⟨d,fun _ _ e _ => h.brownian e⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
