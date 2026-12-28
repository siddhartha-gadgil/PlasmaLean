/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeLocate

/-! # Preserving every common velocity constraint under concatenation -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

theorem Orderly.aligned (q : Orderly D H) (k : ∀ n < Join.length H, Aligned v δ (entry H n)) :
    Aligned v δ (flatten H) := by
  have b (n : ℕ) : ∀ᵐ t ∂volume, Active H t n → ‖deriv (path (entry H n)) t-v‖ ≤ δ := by
    by_cases hn : n < Join.length H
    · exact ((ae_restrict_iff' measurableSet_Icc).mp (k n hn)).mono fun _ e l => e l.2
    exact ae_of_all _ fun _ l => False.elim (hn l.1)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (interior H),
    ae_restrict_of_ae (ae_all_iff.mpr b)] with t l u j
  obtain ⟨m,e⟩ := q.select l
  change ‖deriv (trace H) t - v‖ ≤ δ
  rw [(q.local u e).deriv_eq]
  exact j m e

theorem aligned_meas (v : Space) (δ : ℝ) : MeasurableSet {u : Code | Aligned v δ u} := by
  have x : Continuous (fun p : Code × ℝ => path p.1 p.2) :=
    eval_cont.comp continuous_swap
  apply ae_meas
  exact measurableSet_le
    (((measurable_deriv_with_param (f:=fun u : Code => path u) x).sub measurable_const).norm)
    measurable_const

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
