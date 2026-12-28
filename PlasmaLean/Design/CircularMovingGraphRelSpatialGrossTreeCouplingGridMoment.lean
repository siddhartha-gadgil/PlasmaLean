/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridConditional

/-! # Time-weighted moment identities with data from the initial observation -/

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

/-- A pair of observations depending on the initial and observed state
satisfies the integrated generator rule with every smooth time weight.
Storing the integrability conditions allows exact linear combinations. -/
structure Moment (P : Measure Book) (Q : Measure Marked) (f g : State → State → ℝ) : Prop where
  value : ∀ a b : Stamp, ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α →
    Integrable (fun z => α (z b).1 * f (z a) (z b)) P
  rate : ∀ a : Stamp, ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α →
    Integrable (fun z => α z.2.1 * g (z.1 a) z.2 + deriv α z.2.1 * f (z.1 a) z.2) Q
  equation : ∀ a b : Stamp, a ≤ b → ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α →
    (∫ z, α (z b).1 * f (z a) (z b) ∂P) - (∫ z, α (z a).1 * f (z a) (z a) ∂P) =
      ∫ z in during (instant a) (instant b),
        (α z.2.1 * g (z.1 a) z.2 + deriv α z.2.1 * f (z.1 a) z.2) ∂Q

namespace Moment

/-- Moment identities can be combined linearly. -/
theorem add (p : Moment P Q f g) (q : Moment P Q h k) : Moment P Q
    (fun x z => f x z + h x z) (fun x z => g x z + k x z) := by
  have j (α : ℝ → ℝ) (x z : State) :
      α z.1 * (g x z + k x z) + deriv α z.1 * (f x z + h x z) =
        (α z.1 * g x z + deriv α z.1 * f x z) +
          (α z.1 * k x z + deriv α z.1 * h x z) := by ring
  constructor
  · intro a b α l
    simp only [mul_add]
    exact (p.value a b α l).add (q.value a b α l)
  · intro a α l
    simp only [j]
    exact (p.rate a α l).add (q.rate a α l)
  intro a b m α l
  simp only [j]
  simp only [mul_add]
  rw [integral_add (p.value a b α l) (q.value a b α l),
    integral_add (p.value a a α l) (q.value a a α l),
    integral_add (p.rate a α l).integrableOn (q.rate a α l).integrableOn]
  linarith only [p.equation a b m α l,q.equation a b m α l]

/-- Rewriting the moment functions preserves the generator rule. -/
theorem congr (p : Moment P Q f g) (l : ∀ x z, f x z = h x z) (m : ∀ x z, g x z = k x z) :
    Moment P Q h k := by
  rwa [← funext (fun x => funext (l x)),← funext (fun x => funext (m x))]

end Moment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
