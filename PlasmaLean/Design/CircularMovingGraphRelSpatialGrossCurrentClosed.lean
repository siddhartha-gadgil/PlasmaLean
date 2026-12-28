/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentProbe

/-! # Weak matching determines a spatial vector measure -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u v : Y → Space} {p q : Z → Space}

theorem probe_limit (a : IsClosed A) (m : Measurable u) (k : Measurable v) (i : Integrable v μ)
    (w : Space) :
    Tendsto (fun n => ∫ y, ⟪(probe A n w).v (u y),v y⟫ ∂μ)
      atTop (𝓝 ⟪w,∫ y in u ⁻¹' A, v y ∂μ⟫) := by
  have g := a.measurableSet.preimage m
  rw [← integral_indicator g,← integral_inner (i.indicator g)]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖w‖ * ‖v y‖)
    (fun n => (meas_inner ((probe A n w).v.continuous.measurable.comp m)
      k).aestronglyMeasurable) (i.norm.const_mul _)
  · intro n
    filter_upwards with y
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change ‖probeWeight A n (u y) • w‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (probeWeight_small _ _ _)
  filter_upwards with y
  have h := ((probeWeight_limit a (u y)).smul
    (tendsto_const_nhds (x:=w))).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v y))
  change Tendsto (fun n => ⟪probeWeight A n (u y) • w,v y⟫) _ _
  by_cases e : u y ∈ A
  · simpa only [indicator_of_mem (show y ∈ u ⁻¹' A from e),indicator_of_mem e,one_smul] using h
  simpa only [indicator_of_notMem (show y ∉ u ⁻¹' A from e),indicator_of_notMem e,
    zero_smul,inner_zero_left,inner_zero_right] using h

theorem closed_agree (a : IsClosed A)
    (m : Measurable u) (k : Measurable v) (i : Integrable v μ)
    (n : Measurable p) (l : Measurable q) (j : Integrable q ν)
    (tests : ∀ f : Field, (∫ y, ⟪f.v (u y),v y⟫ ∂μ) = ∫ z, ⟪f.v (p z),q z⟫ ∂ν) :
    (∫ y in u ⁻¹' A, v y ∂μ) = ∫ z in p ⁻¹' A, q z ∂ν := by
  apply ext_inner_left ℝ
  intro w
  have h := probe_limit a m k i w
  simp_rw [tests] at h
  exact tendsto_nhds_unique h (probe_limit a n l j w)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
