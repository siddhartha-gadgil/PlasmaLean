/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLinear

/-! # Linear combinations of past observations with time-dependent kinetic jets -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Any test with a continuous multiplier of the initial phase gives a
two-state moment identity. -/
theorem test (g : u ∈ tests y i) {v : State → ℝ} (c : Continuous v) :
    Moment P Q (fun x z => v x * u.1 z) (fun x z => v x * u.2.1 z) := by
  obtain ⟨C,r⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn c.continuousOn
  have m (a : Stamp) : Measurable (fun z : Book => v (z a)) :=
    c.measurable.comp (measurable_pi_apply _)
  have k (a : Stamp) : ∀ᵐ z ∂P, ‖v (z a)‖ ≤ C := p.inside.mono fun _ e => r _ (e a)
  have j (α : ℝ → ℝ) (x z : State) :
      α z.1 * (v x * u.1 z) = v x * (α z.1 * u.1 z) := by ring
  have q (α : ℝ → ℝ) (x z : State) :
      α z.1 * (v x * u.2.1 z) + deriv α z.1 * (v x * u.1 z) =
        v x * (α z.1 * u.2.1 z + deriv α z.1 * u.1 z) := by ring
  constructor
  · intro a b α l
    simp only [j]
    exact (p.value_int (timed g l) b).bdd_mul (m a).aestronglyMeasurable (k a)
  · intro a α l
    simp only [q]
    exact (p.drift_int (timed g l)).bdd_mul ((m a).comp measurable_fst).aestronglyMeasurable
      (p.lift (k a))
  intro a b h α l
  simp only [q]
  simp only [j]
  exact p.linear h (timed g l) c

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
