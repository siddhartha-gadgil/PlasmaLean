/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridCosts

/-! # The full measured generator martingale on the canonical rational history -/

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

/-- Conditional drift on any event of the sampled filtration. -/
theorem path_event (h : a ≤ b) (g : u ∈ tests y i) {V : Set Book}
    (m : MeasurableSet[observed a] V) :
    (∫ z in V, u.1 (z b) ∂P) - (∫ z in V, u.1 (z a) ∂P) =
      ∫ z in V, along u.2.1 (instant a) (instant b) z ∂P := by
  obtain ⟨k,c⟩ := event_known m
  let w := V.indicator (fun _ => (1:ℝ))
  have r : Measurable w := measurable_const.indicator k
  have l (z : Book) : ‖w z‖ ≤ 1 := by by_cases e : z ∈ V <;> simp [w,e]
  have d (f : Book → ℝ) : (fun z => w (through a z) * f z) = V.indicator f := by
    funext z
    by_cases e : z ∈ V <;> simp [w,c,e]
  have v := p.path_equation h g r l
  rw [d (fun z => u.1 (z b)),d (fun z => u.1 (z a)),d (along _ _ _),
    integral_indicator k,integral_indicator k,integral_indicator k] at v
  exact v

/-- The time integral of the actual causal phase evaluation is the
compensator in the canonical dense-time filtration. -/
theorem martingale (g : u ∈ tests y i) : Martingale (corrected u) observed P := by
  have := p.finite
  refine ⟨p.corrected_adapted g,?_⟩
  intro a b h
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (observed.le a) (p.corrected_int g b)
    (fun _ _ _ => (p.corrected_int g a).integrableOn) _
    (p.corrected_adapted g a).aestronglyMeasurable
  intro V m _
  have j := (p.regularity g).2
  have t := p.along_int j.1 j.2 (instant a) (instant b)
  unfold corrected
  rw [integral_sub (p.value_int g a).restrict (p.accrual_int g a).restrict,
    integral_sub (p.value_int g b).restrict (p.accrual_int g b).restrict,
    integral_congr_ae (ae_restrict_of_ae (p.accrual_add g h)),
    integral_add (p.accrual_int g a).restrict t.restrict]
  linarith only [p.path_event h g m]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
