/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridSquare

/-! # Endpoint and occupation identities using the time left in a window -/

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

namespace Moment
variable (p : Moment P Q f g)
include p

/-- The unweighted change in the observable is integrable. -/
theorem value_int (a b : Stamp) : Integrable (fun z => f (z a) (z b)) P := by
  simpa using p.value a b (fun _ => 1) contDiff_const

/-- Integrability of the corresponding generator. -/
theorem rate_int (a : Stamp) : Integrable (fun z => g (z.1 a) z.2) Q := by
  simpa using p.rate a (fun _ => 1) contDiff_const

/-- A moment vanishing at equal phases has expectation equal to the
integrated generator on the observed window. -/
theorem direct (j : a ≤ b) (e : ∀ x, f x x = 0) :
    (∫ z, f (z a) (z b) ∂P) =
      ∫ z in during (instant a) (instant b), g (z.1 a) z.2 ∂Q := by
  simpa [e] using p.equation a b j (fun _ => 1) contDiff_const

/-- A linear temporal cutoff inserts the observable itself on occupation
space with a minus sign. -/
theorem remainder (r : ℝ) (j : a ≤ b) (e : ∀ x, f x x = 0) :
    (∫ z, (r - (z b).1) * f (z a) (z b) ∂P) =
      ∫ z in during (instant a) (instant b),
        ((r - z.2.1) * g (z.1 a) z.2 - f (z.1 a) z.2) ∂Q := by
  simpa [e,sub_eq_add_neg] using p.equation a b j
    (fun x => r - x) (contDiff_const.sub contDiff_id)

/-- Both terms are integrable together on the whole pulse. -/
theorem remainder_int (a : Stamp) (r : ℝ) :
    Integrable (fun z => (r - z.2.1) * g (z.1 a) z.2 - f (z.1 a) z.2) Q := by
  simpa [sub_eq_add_neg] using p.rate a (fun x => r - x) (contDiff_const.sub contDiff_id)

end Moment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
