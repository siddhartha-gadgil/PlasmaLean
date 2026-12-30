/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingFinite

/-! # Passing first crossings to countably many labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical

namespace Stopping

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] [LinearOrder ι] {ℱ : Filtration ι m}
  {X M : ι → Ω → ℝ} {B : Ω → ℝ} {c : ℝ} {b : ι}

theorem countable (h : Martingale M ℱ μ) (k : Integrable B μ) (t : ∀ a, a ≤ b)
    (n : ∀ᵐ z ∂μ, 0 ≤ M b z + B z) {D : ι → Set Ω}
    (d : ∀ a, MeasurableSet[ℱ a] (D a))
    (y : ∀ a, ∀ᵐ z ∂μ, z ∈ D a → c ≤ M a z + B z) (g : ℕ → ι) :
    c * μ.real (⋃ a, D (g a)) ≤ ∫ z, M b z + B z ∂μ := by
  let E (j : ℕ) := ⋃ a ∈ (Finset.range j).image g, D a
  have mono : Monotone E := by
    intro i j l z h
    obtain ⟨a,u,r⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨a,Finset.image_mono g (Finset.range_mono l) u,r⟩
  have eq : (⋃ j, E j) = ⋃ a, D (g a) := by
    apply Subset.antisymm
    · refine iUnion_subset fun j => iUnion₂_subset fun a m => ?_
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      exact subset_iUnion (fun n => D (g n)) j

    intro z k
    obtain ⟨j,e⟩ := mem_iUnion.mp k
    exact mem_iUnion.mpr ⟨j+1,mem_iUnion₂.mpr ⟨g j,
      Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self j)),e⟩⟩
  have v := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ:=μ) mono)
  rw [eq] at v
  apply le_of_tendsto (v.const_mul c)
  filter_upwards with j
  have i : Integrable (fun z => M b z + B z) μ := (h.integrable b).add k
  exact (finite h k t d y ((Finset.range j).image g)).trans
    (setIntegral_le_integral i n)

end Stopping

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
