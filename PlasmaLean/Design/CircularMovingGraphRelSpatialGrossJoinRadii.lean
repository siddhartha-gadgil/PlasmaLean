/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinFrame

/-! # Deterministic radii below almost surely positive random radii at all late levels -/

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


variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

def stepSize (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem stepSize_limit : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem stepSize_anti : Antitone stepSize := by
  intro n m k
  unfold stepSize
  gcongr

theorem bad_small {b : Y → ℝ} (m : Measurable b) (p : ∀ᵐ z ∂μ, 0 < b z) :
    Tendsto (fun n => μ {z | b z ≤ stepSize n}) atTop (𝓝 0) := by
  let s (n : ℕ) := {z | b z ≤ stepSize n}
  have h : Antitone s := fun _ _ e _ j => le_trans j (stepSize_anti e)
  have k := tendsto_measure_iInter_atTop
    (μ:=μ) (s:=s) (fun _ => (measurableSet_le m measurable_const).nullMeasurableSet)
    h ⟨0,measure_ne_top _ _⟩
  have z : μ (⋂ n, s n) = 0 := by
    rw [ae_iff] at p
    apply measure_mono_null _ p
    intro y hy l
    obtain ⟨n,w⟩ := (stepSize_limit.eventually (gt_mem_nhds l)).exists
    exact (show stepSize n < b y from w).not_ge (mem_iInter.mp hy n)
  rw [z] at k
  exact k

/-- The same positive radii work for almost every sample after a random
finite index. There is no rate assumption on the individual radii. -/
theorem radii {b : ℕ → Y → ℝ} (m : ∀ j, Measurable (b j)) (p : ∀ j, ∀ᵐ z ∂μ, 0 < b j z) :
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ j, μ {z | b j z ≤ r j} ≤ (2⁻¹ : ℝ≥0∞)^j) ∧
      ∀ᵐ z ∂μ, ∀ᶠ j in atTop, r j < b j z := by
  have e (j : ℕ) : ∃ n ≥ j, μ {z | b j z ≤ stepSize n} ≤ (2⁻¹ : ℝ≥0∞)^j := by
    have f : 0 < (2⁻¹ : ℝ≥0∞)^j := pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
    obtain ⟨n,l,u⟩ := ((eventually_ge_atTop j).and
      ((bad_small (m j) (p j)).eventually (gt_mem_nhds f))).exists
    exact ⟨n,l,le_of_lt u⟩
  choose n hn w using e
  have v : (∑' j, μ {z | b j z ≤ stepSize (n j)}) ≠ ⊤ :=
    ((tsum_le_tsum w).trans_lt (by rw [ENNReal.tsum_geometric_two]; simp)).ne
  refine ⟨fun j => stepSize (n j),fun _ => stepSize_pos _,
    squeeze_zero (fun _ => (stepSize_pos _).le) (fun j => stepSize_anti (hn j)) stepSize_limit,
    w,?_⟩
  filter_upwards [ae_eventually_notMem v] with z k
  exact k.mono fun _ h => lt_of_not_ge h

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
