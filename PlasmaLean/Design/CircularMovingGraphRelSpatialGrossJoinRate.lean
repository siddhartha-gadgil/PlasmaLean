/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinVelocity

/-! # Testing the spacetime velocity distribution path by path -/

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
variable {f : Event × Space → ℝ≥0∞}

def rate (B E : Y → ℝ) (X : Y → ℝ → Space) (f : Event × Space → ℝ≥0∞) :=
  (living B E).indicator (fun p => f (velocityAt X p))

def score (B E : Y → ℝ) (X : Y → ℝ → Space) (f : Event × Space → ℝ≥0∞) (u : Y) :=
  ∫⁻ t in Ioc (0:ℝ) 10, rate B E X f (t,u)

theorem Observable.rate_meas (o : Observable B E X) (m : Measurable f) :
    Measurable (rate B E X f) :=
  (m.comp o.joint).indicator (living_measurable o.begins o.ends)

theorem Observable.score_meas (o : Observable B E X) (m : Measurable f) :
    Measurable (score B E X f) :=
  Measurable.lintegral_prod_left (f:=fun t u => rate B E X f (t,u)) (o.rate_meas m)

theorem Observable.test (o : Observable B E X) (m : Measurable f) (μ : Measure Y)
    [IsFiniteMeasure μ] :
    (∫⁻ z, f z ∂velocities μ B E X) = ∫⁻ u, score B E X f u ∂μ := by
  rw [velocities,lintegral_map m o.joint,Action.population,
    ← lintegral_indicator (living_measurable o.begins o.ends)]
  exact lintegral_prod_symm _ (o.rate_meas m).aemeasurable

omit [MeasurableSpace Y] in
theorem rate_live {x : Y} (m : t ∈ Icc (B x) (E x)) :
    rate B E X f (t,x) = f ((t,X x t),deriv (X x) t) :=
  indicator_of_mem (show (t,x) ∈ living B E from m) _

omit [MeasurableSpace Y] in
theorem rate_off {x : Y} (m : t ∉ Icc (B x) (E x)) :
    rate B E X f (t,x) = 0 :=
  indicator_of_notMem (show (t,x) ∉ living B E from m) _

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
