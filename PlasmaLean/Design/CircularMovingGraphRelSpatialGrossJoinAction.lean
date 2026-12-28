/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinVector

/-! # Exact current and action of the assembled spatial curves -/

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

theorem represents (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (l : Enclosed D y i) :
    Current.Represents D (Windows.flow y i h) P first last trace := by
  intro C m
  have b (v : S) (_ : v ∈ Finset.univ) : Integrable
      (fun p : Event => Windows.flow y i (g v) p.1 p.2)
      ((Current.slab (volume.restrict D) 10).restrict C) := by
    obtain ⟨_,_,e⟩ := l.data (r.partition.smooth v v.property) (r.partition.nonneg v v.property)
    exact (e.current_int (t:=10) Clock.finish.property).integrableOn
  rw [field_transfer r j m,← integral_finsetSum _ b]
  apply integral_congr_ae
  filter_upwards with p
  rw [Finset.sum_coe_sort S (fun v => Windows.flow y i (g v) p.1 p.2),r.flux]

/-- Integral of squared speed of the full trajectories, weighted by
their living population. -/
def pathAction (P : Measure (Route S)) :=
  ∫ p, ‖deriv (trace p.2) p.1‖^2 ∂Action.population P first last

theorem window_square (a : Segments D y i w v δ) :
    Integrable (fun p => ‖p.2‖^2) (windowVelocities a) :=
  (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
    (window_meas a).joint.aemeasurable).mpr (derivative_square_int a.lift.paths).integrableOn

theorem pathAction_eq (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    pathAction P = ∑ v : S, (a v).action := by
  have m : Measurable (fun p : Event × Space => ‖p.2‖^2) := measurable_snd.norm.pow_const 2
  refine (transfer_test r j m (fun v => window_square (a v))).trans ?_
  exact Finset.sum_congr rfl fun v _ => live_bound (a v).lift.paths

theorem pathAction_gap (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Windows.microscopic D y i h - pathAction P ∈ Icc 0 (δ^2 * occupancy D y i h) := by
  rw [pathAction_eq r j]
  exact r.partition.approximation a l b n

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
