/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMart

/-! # Observed-event identities for two-state kinetic moments -/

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
variable {f g h k : State → State → ℝ}
variable {V : Set Book} {d : Stamp}

/-- Test the variation from a fixed starting observation on a later
interval, conditioned on any event known at the start of that interval. -/
structure LaterMoment (P : Measure Book) (Q : Measure Marked) (f g : State → State → ℝ) : Prop where
  value : ∀ a b : Stamp, Integrable (fun z => f (z a) (z b)) P
  rate : ∀ a : Stamp, Integrable (fun z => g (z.1 a) z.2) Q
  equation : ∀ a c d : Stamp, a ≤ c → c ≤ d → ∀ V : Set Book, MeasurableSet[observed c] V →
    (∫ z in V, f (z a) (z d) ∂P) - (∫ z in V, f (z a) (z c) ∂P) =
      ∫ z in Prod.fst ⁻¹' V ∩ during (instant c) (instant d), g (z.1 a) z.2 ∂Q

namespace LaterMoment

/-- Sums permit polarization with any number of earlier coefficients. -/
theorem add (p : LaterMoment P Q f g) (q : LaterMoment P Q h k) :
    LaterMoment P Q (fun x z => f x z + h x z) (fun x z => g x z + k x z) := by
  refine ⟨fun a b => (p.value a b).add (q.value a b),
    fun a => (p.rate a).add (q.rate a),?_⟩
  intro a c d l m V v
  rw [integral_add (p.value a d).restrict (q.value a d).restrict,
    integral_add (p.value a c).restrict (q.value a c).restrict,
    integral_add (p.rate a).restrict (q.rate a).restrict]
  linarith only [p.equation a c d l m V v,q.equation a c d l m V v]

/-- Pointwise identities may normalize both expressions. -/
theorem congr (p : LaterMoment P Q f g) (l : ∀ x z, f x z = h x z) (m : ∀ x z, g x z = k x z) :
    LaterMoment P Q h k := by
  rwa [← funext (fun x => funext (l x)),← funext (fun x => funext (m x))]

end LaterMoment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
