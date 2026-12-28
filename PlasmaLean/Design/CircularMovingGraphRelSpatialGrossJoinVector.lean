/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinDistribution

/-! # Borel vector current is preserved on the living histories -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}

def fieldTest (C : Set Event) : Event × Space → Space :=
  (Prod.fst ⁻¹' C).indicator Prod.snd

theorem field_meas {C : Set Event} (m : MeasurableSet C) : Measurable (fieldTest C) :=
  measurable_snd.indicator (m.preimage measurable_fst)

theorem field_integrable (a : Segments D y i w v δ) {C : Set Event} (m : MeasurableSet C) :
    Integrable (fieldTest C) (windowVelocities a) := by
  have b : Integrable Prod.snd (windowVelocities a) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (window_meas a).joint.aemeasurable).mpr
        (velocity_int a.lift.paths (t:=10) Clock.finish.property).integrableOn
  exact b.indicator (m.preimage measurable_fst)

theorem field_integral (μ : Measure Y) (o : Observable B E X) {C : Set Event}
    (m : MeasurableSet C) :
    (∫ p, fieldTest C (velocityAt X p) ∂Action.population μ B E) =
      ∫ p in living B E ∩ {p : ℝ × Y | (p.1,X p.2 p.1) ∈ C},
        deriv (X p.2) p.1 ∂Current.slab μ 10 := by
  have b : MeasurableSet {p : ℝ × Y | (p.1,X p.2 p.1) ∈ C} := m.preimage o.joint.fst
  rw [inter_comm,← Measure.restrict_restrict b,← integral_indicator b]
  rfl

theorem field_transfer (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    {C : Set Event} (m : MeasurableSet C) :
    (∫ p in living first last ∩ {p : ℝ × Route S | (p.1,trace p.2 p.1) ∈ C},
        deriv (trace p.2) p.1 ∂Current.slab P 10) =
      ∑ v : S, ∫ p in C, Windows.flow y i (g v) p.1 p.2 ∂Current.slab (volume.restrict D) 10 := by
  rw [← field_integral P trace_observable m,
    transfer_test r j (field_meas m) (fun v => field_integrable (a v) m)]
  exact Finset.sum_congr rfl fun v _ =>
    (field_integral (a v).μ (window_meas (a v)) m).trans ((a v).lift.represents C m)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
