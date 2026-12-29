/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragField

/-! # The two-zone drag survey and its detector assumptions -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {τ b c Λ k t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {D : Set Space}
    {E F : Space → Draw → ℝ → ℝ}

/-- Four drag parameters may be specified independently in the two
homogeneous regions. The clocks here are in nominal seconds. -/
structure Regime (u : ℝ) where
  slowing : ℝ
  critical : ℝ
  pos : 0 < slowing
  range : critical ∈ Icc 300 700
  interval : u ∈ Icc (1.10 * slowing) 10

structure Survey (d : Device τ b) (Λ k t : ℝ) (D : Set Space)
    (i o : Regime (t/k)) (E : Space → Draw → ℝ → ℝ) (c : ℝ) : Prop where
  resolved : Resolved E
  inner : ∀ᵐ w ∂volume.restrict D, w ∈ central d Λ k →
    Detector (μ:=marks d.a c) i.slowing i.critical (t/k) (birthK d.a) (E w)
  outer : ∀ᵐ w ∂volume.restrict D, w ∉ central d Λ k →
    Detector (μ:=marks d.a c) o.slowing o.critical (t/k) (birthK d.a) (E w)

open scoped Classical in
def field (d : Device τ b) (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (Λ k t l : ℝ) (E : Space → Draw → ℝ → ℝ) (w : Space) :=
  if w ∈ central d Λ k then signal x k t l (E w) else signal y k t l (E w)

theorem measurable_central : MeasurableSet (central d Λ k) :=
  (d.v.dom.oi.measurableSet.preimage (back_meas (SI.light*Λ))).preimage (back_meas k)

variable {i o : Regime (t/k)} {l : ℝ}

theorem Survey.integrable (s : Survey d Λ k t D i o E c) (m : 0 < volume.real D) :
    IntegrableOn (field d x y Λ k t l E) D := by
  classical
  have pos := ENNReal.toReal_pos_iff.mp m
  let : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact pos.2⟩
  have f : Measurable (field d x y Λ k t l E) :=
    Measurable.ite measurable_central (signal_measurable x s.resolved)
      (signal_measurable y s.resolved)
  apply Integrable.of_bound f.aestronglyMeasurable
    (max (ceiling d.a c 1 k t) (ceiling d.a c 0.9 k t))
  filter_upwards [s.inner,s.outer] with w h j
  unfold field
  by_cases u : w ∈ central d Λ k
  · rw [ite_eq_left u]
    exact (signal_bound x i.interval.2 (h u)).trans (le_max_left _ _)
  rw [ite_eq_right u]
  exact (signal_bound y o.interval.2 (j u)).trans (le_max_right _ _)

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
