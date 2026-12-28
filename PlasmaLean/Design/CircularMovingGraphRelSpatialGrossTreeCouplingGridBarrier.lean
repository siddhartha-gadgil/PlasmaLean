/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridStop

/-! # Conditional variation and finite stopping estimates -/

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
variable {γ : ℝ} {q : Marked → ℝ}

namespace LaterMoment
variable (p : LaterMoment P Q f g)
include p

/-- The generator majorant controls a variation on every prior event. -/
theorem change (j : a ≤ c) (l : c ≤ b) (m : MeasurableSet[observed c] V)
    (i : Integrable q Q) (n : 0 ≤ᵐ[Q] q) (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z) :
    (∫ z in V, f (z a) (z b) ∂P) - (∫ z in V, f (z a) (z c) ∂P) ≤
      ∫ z in during (instant c) (instant b), q z ∂Q := by
  rw [p.equation a c b j l V m]
  apply (integral_mono_ae (p.rate a).restrict i.restrict (ae_restrict_of_ae w)).trans
  exact setIntegral_mono_set i.integrableOn (ae_restrict_of_ae n)
    (ae_of_all _ fun _ h => h.2)

/-- The stopped payment is integrable over the complete history law. -/
theorem stopped_int [IsFiniteMeasure P] (m : MeasurableSet (safe f γ a F)) (b : Stamp) :
    Integrable (stopped f γ a b F) P := by
  classical
  exact Integrable.piecewise m.nullMeasurableSet
    (p.value a b).integrableOn (integrable_const γ).integrableOn

/-- Stopping at one additional observation costs at most the integrated
majorant over the last time window. -/
theorem extend [IsFiniteMeasure P] (j : a ≤ c) (l : c ≤ b)
    (m : MeasurableSet[observed c] (safe f γ a (insert c F)))
    (r : MeasurableSet (safe f γ a F)) (i : Integrable q Q)
    (n : 0 ≤ᵐ[Q] q) (w : ∀ᵐ z ∂Q, g (z.1 a) z.2 ≤ q z) :
    (∫ z, stopped f γ a b (insert c F) z ∂P) ≤
      (∫ z, stopped f γ a c F z ∂P) + ∫ z in during (instant c) (instant b), q z ∂Q := by
  have k := (event_known m).1
  have v := p.stopped_int r c
  have u : Integrable (fun z => f (z a) (z b) - f (z a) (z c)) P :=
    (p.value a b).sub (p.value a c)
  apply (integral_mono (p.stopped_int k b) (v.add (u.indicator k)) (stopped_step f γ a b c F)).trans
  simp only [Pi.add_apply]
  rw [integral_add v (u.indicator k),integral_indicator k,
    integral_sub (p.value a b).restrict (p.value a c).restrict]
  exact add_le_add le_rfl (p.change j l m i n w)

end LaterMoment

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
