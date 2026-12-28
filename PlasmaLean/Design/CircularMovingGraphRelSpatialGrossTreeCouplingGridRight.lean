/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDominated

/-! # Passing an observed event to the value at a real pulse instant -/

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

/-- Rational approximations from the right allow an event known at the
target time to remain known at all the approximating times. -/
theorem upper_times (v : I) : ∃ a : ℕ → Stamp, (∀ n, v.val ≤ instant (a n)) ∧
    Tendsto (fun n => instant (a n)) atTop (𝓝 v.val) := by
  choose a j k using fun n : ℕ =>
    upper_stamp (s:=v.val) v.property (show 0 < 1 / (n+1:ℝ) by positivity)
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add v.val
  rw [add_zero] at l
  exact ⟨a,j,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l j
    (fun n => (k n).le)⟩


namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Real-time recovery along any sequence approaching the instant.
No distinction between a left limit and a right limit is needed. -/
theorem real_recovery (j : u ∈ tests y i) {a : ℕ → Stamp}
    (k : Tendsto (fun n => instant (a n)) atTop (𝓝 v.val)) :
    ∀ᵐ z ∂P, Tendsto (fun n => corrected u (a n) z) atTop (𝓝 (realCorrected u v z)) := by
  filter_upwards [p.primitive j,p.real_value j] with z h e
  rw [e.1]
  have t := (h.1 v.val v.property).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall fun n => (a n).property⟩)
  exact t.congr' (Eventually.of_forall fun n => (h.2 _).symm)

/-- Conditional expectations in event form pass to real times by ordinary
dominated convergence with the one envelope on full histories. -/
theorem real_event_limit (j : u ∈ tests y i) {a : ℕ → Stamp}
    (k : Tendsto (fun n => instant (a n)) atTop (𝓝 v.val)) (V : Set Book) :
    Tendsto (fun n => ∫ z in V, corrected u (a n) z ∂P) atTop
      (𝓝 (∫ z in V, realCorrected u v z ∂P)) := by
  obtain ⟨H,m,h⟩ := p.real_bound j
  exact tendsto_integral_of_dominated_convergence H
    (fun n => ((p.corrected_int j (a n)).restrict).aestronglyMeasurable)
    m.restrict (fun n => ae_restrict_of_ae (h.mono fun _ e => e.2.1 (a n)))
    (ae_restrict_of_ae (p.real_recovery j k))

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
