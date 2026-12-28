/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockIntegrate

/-! # Realizing an ordered family of spatial and clock marginals -/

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


/-- A compact family ordered in the light cone, tested only by smooth
nonnegative increasing functions. -/
structure Chain (K : Set (ℝ × Space)) (π : Time → Measure (ℝ × Space)) : Prop where
  compact : IsCompact K
  inhabited : K.Nonempty
  held : ∀ t, Held K (π t)
  same : ∀ s t, (π s).real univ = (π t).real univ
  up : ∀ s t, s ≤ t → Checks (π s) (π t)

variable {π : Time → Measure (ℝ × Space)}

theorem Chain.ordered (c : Chain K π) :
    Ordered K (fun t => (c.held t).evaluate c.compact) := by
  refine ⟨c.compact,c.inhabited,?_,?_⟩
  · intro t f p
    exact integral_nonneg_of_ae ((c.held t).support.mono fun z hz => p z hz)
  intro s t l f a
  exact (c.up s t l).all c.compact (c.held s) (c.held t) (c.same s t) f a

theorem Chain.realize (c : Chain K π) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (Z : Time → Y → ℝ × Space),
      IsFiniteMeasure μ ∧ (∀ t, Measurable (Z t)) ∧
      (∀ y, (fun t => Z t y) ∈ paths K) ∧ ∀ t, μ.map (Z t) = π t := by
  obtain ⟨Y,σ,μ,Z,k,m,h,e⟩ := c.ordered.represent
  refine ⟨Y,σ,μ,Z,k,m,h,?_⟩
  intro t
  let := (c.held t).finite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (integral_map (μ:=μ) (m t).aemeasurable f.continuous.aestronglyMeasurable).trans
    (e t f.toContinuousMap)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
