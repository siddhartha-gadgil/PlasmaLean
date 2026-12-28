/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCuts

/-! # The mean concatenation loss is bounded using the child endpoint mass -/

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
variable {M : S → Measure Code}

variable {F : Probe} {s : ℝ}

def expect (F : Probe) (s : ℝ) (μ : Measure Code) := ∫ u, cost F s u ∂μ

def mass (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  (Splice.starts D y i h).real univ

theorem Basic.mass (q : Basic D y i h μ) : μ.real univ = Tree.mass D y i h := by
  rw [Tree.mass,← q.starts,measureReal_def,measureReal_def,
    Measure.map_apply left_meas MeasurableSet.univ,preimage_univ]

theorem Family.cost_int (r : Family D y i δ h g M) (F : Probe) (s : ℝ) :
    Integrable (cost F s) (pooled M) := by
  let := r.finite
  apply Integrable.of_bound (cost_cont F s).measurable.aestronglyMeasurable (F.bound * 10)
  apply pooled_ae
  intro v
  filter_upwards [(r.children v).paths] with u b
  exact costBound b (fun _ => F.bounded _)

theorem Family.integral (r : Family D y i δ h g M) (F : Probe) (s : ℝ) :
    expect F s (pooled M) = ∑ v : S, expect F s (M v) :=
  integral_finsetSum_measure (fun v _ => (r.children v).cost_int F s)

theorem Family.count (r : Family D y i δ h g M) (j : Assembly D y i h M P) :
    Integrable (fun H => (Join.length H : ℝ)) P ∧
      (∫ H, (Join.length H : ℝ) ∂P) = ∑ v : S, mass D y i (g v) := by
  let := r.finite
  have e := tally_eq j (measurable_const (a:=(1:ℝ))) (integrable_const _)
  have w : tally (fun _ => 1) = fun H => (Join.length H : ℝ) := by
    ext H
    simp [tally]
  rw [w] at e
  refine ⟨e.1,e.2.trans ?_⟩
  let (v : S) := (r.children v).finite
  rw [pooled,integral_finsetSum_measure (fun _ _ => integrable_const _)]
  exact Finset.sum_congr rfl fun v _ => by
    rw [integral_const,smul_eq_mul,mul_one,(r.children v).mass]

theorem Family.loss (r : Family D y i δ h g M) (j : Assembly D y i h M P)
    (F : Probe) (k : 0 ≤ s) :
    ‖expect F s (P.map flatten) - ∑ v : S, expect F s (M v)‖ ≤
      2 * F.bound * s * (∑ v : S, mass D y i (g v)) := by
  have m := (cost_cont F s).measurable
  have b := (integrable_map_measure m.aestronglyMeasurable flatten_meas.aemeasurable).mp
    ((r.merge j).cost_int F s)
  obtain ⟨u,e⟩ := tally_eq j m (r.cost_int F s)
  obtain ⟨l,v⟩ := r.count j
  rw [← r.integral,expect,expect,integral_map flatten_meas.aemeasurable m.aestronglyMeasurable,
    ← e,← v,← integral_const_mul]
  have n : Integrable (fun H => cost F s (flatten H)) P := b
  rw [← integral_sub n u]
  exact norm_integral_le_of_norm_le (l.const_mul _) ((r.orderly j).mono fun _ z => z.defect F k)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
