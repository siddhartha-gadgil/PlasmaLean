/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossScenarios

/-! # A deterministic first-exit envelope for all possible subluminal histories -/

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


namespace Gross

/-- Every possible start of a crossing lies within ten light-seconds
of the boundary, including trajectories born after launch. -/
def risk (A : Set Space) :=
  A ∩ cthickening (SI.light*10) (frontier A)

theorem risk_measurable {A : Set Space} (m : MeasurableSet A) :
    MeasurableSet (risk A) := m.inter isClosed_cthickening.measurableSet

/-- This event includes paths which have already returned by pulse end.
It need not be a measurable subset of an abstract collection of paths. -/
def exited (A : Set Space) (u : ℝ) (X : ℝ → Space) :=
  u ∈ I ∧ X u ∈ A ∧ ∃ t ∈ I, u ≤ t ∧ X t ∉ A

def causal (u : ℝ) (X : ℝ → Space) :=
  ∀ t ∈ I, u ≤ t → dist (X u) (X t) ≤ SI.light*(t-u)

theorem possible {A : Set Space} {u : ℝ} {X : ℝ → Space}
    (h : exited A u X) (k : causal u X) : X u ∈ risk A := by
  obtain ⟨hu,hx,t,ht,ut,out⟩ := h
  have ne : A ≠ univ := fun e => out (e.symm.subset (mem_univ _))
  obtain ⟨z,hz,e⟩ := exists_mem_frontier_infDist_compl_eq_dist hx ne
  have d : dist (X u) z ≤ SI.light*10 :=
    e.symm.le.trans ((infDist_le_dist_of_mem (show X t ∈ Aᶜ from out)).trans
      ((k t ht ut).trans (mul_le_mul_of_nonneg_left
        ((sub_le_self _ hu.1).trans ht.2) light_pos.le)))
  exact ⟨hx,mem_cthickening_of_dist_le _ _ _ _ hz d⟩

/-- A conditional path estimate. The measure of starts may be dominated
by any specified spatial inventory on the cell. No stochastic lifting
or choice of a characteristic flow is required. -/
theorem exits_le {A : Set Space} (m : MeasurableSet A)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (b : Y → ℝ) (X : Y → ℝ → Space)
    (fast : ∀ᵐ y ∂μ, causal (b y) (X y)) (stock : Set Space → ℝ)
    (dom : ∀ U ⊆ A, MeasurableSet U →
      μ {y | b y ∈ I ∧ X y (b y) ∈ U} ≤ ENNReal.ofReal (stock U))
    {frac : ℝ} (bound : stock (risk A) ≤ frac * stock A) :
    μ {y | exited A (b y) (X y)} ≤ ENNReal.ofReal (frac * stock A) := by
  refine le_trans ?_ ((dom (risk A) inter_subset_left
    (risk_measurable m)).trans (ENNReal.ofReal_le_ofReal bound))
  apply measure_mono_ae
  filter_upwards [fast] with y h hy
  exact ⟨hy.1,possible hy h⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
