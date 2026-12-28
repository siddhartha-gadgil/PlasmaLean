/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPairing

/-! # Exact squared discrepancy of the coupling -/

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

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

theorem square_int {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {v : Y → Space} (m : Measurable v) (h : ∀ᵐ z ∂μ, ‖v z‖ ≤ SI.light) :
    Integrable (fun z => ‖v z‖^2) μ := by
  apply (integrable_const (SI.light^2)).mono' (m.norm.pow_const 2).aestronglyMeasurable
  filter_upwards [h] with z k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) k _

theorem Complete.variance (q : Complete h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    (∫ z, discrepancy z ^ 2 ∂coupled a P) =
      Windows.microscopic D y i h - pathAction P := by
  let := q.finite_coupling
  have i : Integrable (fun z => ‖pathSpeed trace z.1‖ ^ 2) (coupled a P) :=
    square_int (trace_observable.joint.snd.comp measurable_fst) q.speed
  have j := q.inner_int.const_mul (2:ℝ)
  have k : Integrable (fun z => ‖transportVelocity z.2‖ ^ 2) (coupled a P) :=
    square_int (measurable_transportVelocity.comp measurable_snd)
      (ae_of_all _ (fun z => speed_cap z.2))
  have u (z : Pair S) : discrepancy z = ‖pathSpeed trace z.1 - transportVelocity z.2‖ :=
    norm_sub_rev _ _
  simp only [u,norm_sub_sq_real]
  rw [integral_add (i.sub' j) k,integral_sub i j,integral_const_mul,q.pair,q.trace_square,
    q.mark_square l b n]
  ring

theorem Complete.cost (q : Complete h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    (∫ z, discrepancy z ^ 2 ∂coupled a P) ≤ δ^2 * occupancy D y i h := by
  rw [q.variance l b n]
  exact (pathAction_gap q.resolution q.joined l b n).2

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
