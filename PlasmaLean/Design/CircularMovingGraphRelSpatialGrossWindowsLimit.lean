/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsGap

/-! # Convergence to the full velocity second moment at every site -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

theorem Resolution.second (r : Resolution i δ S h g) (y : SI.System W) (z : ℝ × Space) :
    ∑ v ∈ S, Windows.second (cloud y i (g v)) z = Windows.second (cloud y i h) z := by
  unfold Windows.second
  rw [← r.measure,integral_finsetSum_measure (μ:=fun v => cloud y i (g v) z) (fun v hv =>
    second_int (weighted_law y i (r.smooth v hv) (r.nonneg v hv)) z)]

theorem Resolution.lower (r : Resolution i δ S h g) (y : SI.System W) (t : ℝ) (x : Space) :
    ∑ v ∈ S, contribution y i (g v) t x ≤ Windows.second (cloud y i h) (t,x) := by
  rw [← r.second]
  exact Finset.sum_le_sum (fun v hv =>
    second_bound (weighted_law y i (r.smooth v hv) (r.nonneg v hv)) (t,x))

theorem Resolution.upper (r : Resolution i δ S h g) (y : SI.System W) (t : ℝ) (x : Space) :
    Windows.second (cloud y i h) (t,x) ≤
      (∑ v ∈ S, contribution y i (g v) t x) + δ^2 * (y.u i).moment h t x := by
  have q := Finset.sum_le_sum (fun v hv =>
    (r.around v hv).gap y (r.smooth v hv) (r.nonneg v hv) (t,x))
  rw [r.second,Finset.sum_add_distrib,← Finset.mul_sum,r.density] at q
  exact q

theorem Resolution.strict (r : Resolution i δ S h g) (y : SI.System W)
    (p : 0 < (y.u i).moment h t x) :
    ∑ v ∈ S, contribution y i (g v) t x < Windows.second (cloud y i h) (t,x) := by
  rw [← r.second]
  apply Finset.sum_lt_sum (fun v hv =>
    second_bound (weighted_law y i (r.smooth v hv) (r.nonneg v hv)) (t,x))
  rw [← r.density] at p
  have q : ∃ v ∈ S, 0 < (y.u i).moment (g v) t x := by
    by_contra! d
    exact p.not_ge (Finset.sum_nonpos d)
  obtain ⟨v,hv,b⟩ := q
  exact ⟨v,hv,second_strict (z:=(t,x))
    (weighted_law y i (r.smooth v hv) (r.nonneg v hv)) b⟩

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
