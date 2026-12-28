/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionInstant

/-! # Testing a vector measure against bounded measurable fields -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u : Y → ℝ × Space} {v : Y → Space}
    {p : Z → ℝ × Space} {q : Z → Space} {F : ℝ × Space → Space}

theorem simple_test (m : Measurable u) (i : Integrable v μ)
    (f : SimpleFunc (ℝ × Space) Space) :
    (∫ y, ⟪f (u y),v y⟫ ∂μ) =
      ∑ w ∈ f.range, ⟪w,∫ y in u ⁻¹' (f ⁻¹' {w}), v y ∂μ⟫ := by
  classical
  let g (w : Space) := (u ⁻¹' (f ⁻¹' {w})).indicator (fun y => ⟪w,v y⟫)
  have l (w : Space) : MeasurableSet (u ⁻¹' (f ⁻¹' {w})) :=
    (f.measurableSet_fiber w).preimage m
  have k (y) : ⟪f (u y),v y⟫ = ∑ w ∈ f.range, g w y := by
    rw [Finset.sum_eq_single_of_mem _ (f.mem_range_self (u y))]
    · exact (indicator_of_mem (show y ∈ u ⁻¹' (f ⁻¹' {f (u y)}) from rfl)
        (fun z => ⟪f (u y),v z⟫)).symm
    intro w _ a
    exact indicator_of_notMem (show y ∉ u ⁻¹' (f ⁻¹' {w}) from Ne.symm a) (fun z => ⟪w,v z⟫)
  simp_rw [k]
  rw [integral_finsetSum _ (f:=g) (fun w _ => (i.const_inner w).indicator (l w))]
  exact Finset.sum_congr rfl fun w _ =>
    (integral_indicator (l w)).trans (integral_inner i.integrableOn w)

def approximants (m : Measurable F) (n : ℕ) : SimpleFunc (ℝ × Space) Space :=
  SimpleFunc.approxOn F m univ 0 (mem_univ _) n

theorem test_limit (b : Measurable F) (m : Measurable u)
    (k : Measurable v) (i : Integrable v μ)
    (h : ∀ᵐ y ∂μ, ‖F (u y)‖ ≤ SI.light) :
    Tendsto (fun n => ∫ y, ⟪approximants b n (u y),v y⟫ ∂μ)
      atTop (𝓝 (∫ y, ⟪F (u y),v y⟫ ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => (SI.light+SI.light)*‖v y‖)
    (fun n => (meas_inner ((approximants b n).measurable.comp m) k).aestronglyMeasurable)
    (i.norm.const_mul _)
  · intro n
    filter_upwards [h] with y hy
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((SimpleFunc.norm_approxOn_zero_le b (mem_univ _) (u y) n).trans
        (add_le_add hy hy)) (norm_nonneg _))
  filter_upwards with y
  exact (SimpleFunc.tendsto_approxOn b (mem_univ _)
    (subset_closure (mem_univ (F (u y))))).inner tendsto_const_nhds

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
