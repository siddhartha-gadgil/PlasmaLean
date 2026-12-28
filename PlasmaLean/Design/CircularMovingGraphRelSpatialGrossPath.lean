/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossOrigin

/-! # First-exit bounds for every compatible history measure -/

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


namespace Gross

variable {g : Signals} {u : ℝ → Space → Cell} {A : Set Space} {frac : ℝ}
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (b : Y → ℝ) (X : Y → ℝ → Space)

/-- A history contributes once if it ever leaves the region, even if
it returns. For launch populations take the start time identically zero.
The bound is on outer measure, with no measurability assumption on the
exit map and no existence claim about an underlying history law. -/
theorem Exposure.launch_exits (h : Exposure g u A frac) (i : PulseSpecies)
    (fast : ∀ᵐ y ∂μ, causal (b y) (X y))
    (dom : ∀ U ⊆ A, MeasurableSet U →
      μ {y | b y ∈ I ∧ X y (b y) ∈ U} ≤ ENNReal.ofReal (population g U i)) :
    μ {y | exited A (b y) (X y)} ≤ ENNReal.ofReal (frac * population g A i) :=
  exits_le h.thin.meas μ b X fast (fun U => population g U i) dom (h.launch i)

/-- Histories of later births may use an arbitrary production cohort
on any measurable set of pulse times. -/
theorem Exposure.birth_exits (h : Exposure g u A frac) (F : ℝ → Cell → ℝ)
    {J : Set ℝ} (j : J ⊆ I) (m : MeasurableSet J)
    (fast : ∀ᵐ y ∂μ, causal (b y) (X y))
    (dom : ∀ U ⊆ A, MeasurableSet U →
      μ {y | b y ∈ I ∧ X y (b y) ∈ U} ≤ ENNReal.ofReal (produced u F J U)) :
    μ {y | exited A (b y) (X y)} ≤ ENNReal.ofReal (frac * produced u F J A) :=
  exits_le h.thin.meas μ b X fast _ dom (h.later _ _ j m)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
