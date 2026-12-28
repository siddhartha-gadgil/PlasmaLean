/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockBirth

/-! # First exits including returns and arbitrary birth cohorts -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- A fixed time slice and every measurable birth cohort satisfy
fractional first-exit estimates, with a single path law across all
cuts. The paths freeze at removal, so later removals are not exits.
The event includes paths that have returned before the pulse ends. -/
structure Escape (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space)
    (A : Set Space) (frac : ℝ) : Prop where
  slice : ∀ a ∈ I,
    μ {y | B y ≤ a ∧ a ≤ E y ∧ exited A a (X y)} ≤
      ENNReal.ofReal frac * μ {y | B y ≤ a ∧ a ≤ E y ∧ X y a ∈ A}
  cohort : ∀ T : Set ℝ, MeasurableSet T →
    μ {y | B y ∈ T ∧ exited A (B y) (X y)} ≤
      ENNReal.ofReal frac * μ {y | B y ∈ T ∧ X y (B y) ∈ A}

variable {frac : ℝ}

theorem SpatialLaw.escape (h : SpatialLaw D ρ S μ B E X)
    (f : Uniform A ρ) (s : Uniform A S) (e : A ⊆ D) (u : Thin A frac) :
    Escape μ B E X A frac := by
  obtain ⟨_,_,_,_,_,w,_⟩ := h.accepted
  have v (y : Y) (t : ℝ) : causal t (X y) := fun a _ l => (h.motion y).speed t a l
  constructor
  · intro a ha
    refine le_trans (measure_mono (t:={y | B y ≤ a ∧ a ≤ E y ∧ X y a ∈ risk A})
      fun y l => ⟨l.1,l.2.1,possible l.2.2 (v y a)⟩) ?_
    rw [h.active _ ha _ (risk_measurable u.meas),h.active _ ha _ u.meas]
    exact f.stock ha e w.reg u
  intro T m
  refine le_trans ?_ (h.origins f s e u m)
  exact measure_mono fun y l => ⟨l.1,possible l.2 (v y _)⟩

/-- Every path law with the measured stocks and endpoints has the
same escape bound. Such laws exist without any extra path hypothesis. -/
def Protected (D : Set Space) (ρ S : ℝ → Space → ℝ) (A : Set Space) (frac : ℝ) : Prop :=
  Realized D ρ S ∧ ∀ {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {B E : Y → ℝ} {X : Y → ℝ → Space}, SpatialLaw D ρ S μ B E X → Escape μ B E X A frac

theorem Admitted.protected (h : Admitted D ρ S)
    (f : Uniform A ρ) (s : Uniform A S) (e : A ⊆ D) (u : Thin A frac) :
    Protected D ρ S A frac :=
  ⟨h.realize,fun q => q.escape f s e u⟩

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
