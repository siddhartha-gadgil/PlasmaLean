/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxNull

/-! # Uniform small mass in narrow intervals with atomless centers -/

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
namespace Relaxation


variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} {b : ℝ}

/-- A finite measure with no atom at a value gives arbitrarily small
closed intervals about the value, measured after pullback. -/
theorem light_interval (m : Measurable F) (n : ∀ᵐ x ∂μ, F x ≠ b)
    {δ : ℝ} (p : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ μ.real {x | |F x-b| ≤ e} < δ := by
  let S := fun e : ℝ => {x | |F x-b| ≤ e}
  have s (e : ℝ) : MeasurableSet (S e) :=
    measurableSet_le (continuous_abs.measurable.comp (m.sub (measurable_const (a:=b)))) measurable_const
  let f (e : ℝ) := (S e).indicator (fun _ => (1:ℝ))
  have t : Tendsto (fun e => ∫ x, f e x ∂μ) (𝓝[>] 0) (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _
      _ (integrable_const _)
    · filter_upwards [n] with x h
      have k : 0 < |F x - b| := abs_pos.mpr (sub_ne_zero.mpr h)
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with e he
      exact (indicator_of_notMem (show x ∉ S e from not_le.mpr he) _).symm
    · exact .of_forall fun e => (measurable_const.indicator (s e)).aestronglyMeasurable
    · refine .of_forall fun e => .of_forall fun x => ?_
      by_cases h : x ∈ S e <;> simp [f,h]
  rw [integral_zero] at t
  obtain ⟨e,pe,he⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds p))).exists
  refine ⟨e,pe,?_⟩
  change (∫ x, f e x ∂μ) < δ at he
  simpa only [f,integral_indicator_const (1:ℝ) (s e), smul_eq_mul, mul_one] using he

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
