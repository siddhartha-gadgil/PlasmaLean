/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingActive

/-! # Common exceptional sets for countably many kinetic test observations -/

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
variable {K L : Kernel State State}

/-- A fixed countable family of tests can be checked at the same input,
together with both cone supports and the full Borel occupation clock.
In particular, the family may contain all rational polynomial tensors. -/
theorem Conditional.countable (p : Conditional D y i r s K L)
    {S : Set (Transition.Jet State)} (c : S.Countable)
    (m : ∀ u ∈ S, u ∈ tests y i) :
    ∀ᵐ x ∂incoming D y i r s, x ∈ chamber D y i r s ∧
      (∀ᵐ z ∂K x, z ∈ chamber D y i r s ∧ causal (x,z)) ∧
      (∀ᵐ z ∂L x, z ∈ chamber D y i r s ∧ causal (x,z)) ∧
      (L x).map Prod.fst = elapsed r s x.1 (K x) ∧
      ∀ u ∈ S, Integrable u.1 (K x) ∧ Integrable u.2.1 (L x) ∧
        (∫ z, u.1 z ∂K x) - u.1 x = ∫ z, u.2.1 z ∂L x := by
  have := c.to_subtype
  have q : ∀ᵐ x ∂incoming D y i r s, ∀ u : S,
      Integrable u.val.1 (K x) ∧ Integrable u.val.2.1 (L x) ∧
      (∫ z, u.val.1 z ∂K x) - u.val.1 x = ∫ z, u.val.2.1 z ∂L x :=
    ae_all_iff.mpr fun u => p.dynkin (m _ u.property)
  filter_upwards [p.support,p.clock,q] with x h e b
  exact ⟨h.1,h.2.1,h.2.2,e,fun u w => b ⟨u,w⟩⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
