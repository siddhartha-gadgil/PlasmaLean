/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingCountable

/-! # First contact for continuous observations -/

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

open TopologicalSpace

/-- First contact estimate with a random integrable allowance. The law
need only have continuous paths almost everywhere. The left side uses
outer measure, so no measurability assumption on the hit event is needed. -/
theorem contact [TopologicalSpace ι] [SeparableSpace ι]
    (h : Martingale M ℱ μ) (k : Integrable B μ) (t : ∀ a, a ≤ b)
    (d : ∀ a, Measurable[ℱ a] (X a))
    (n : ∀ᵐ z ∂μ, 0 ≤ X b z)
    (p : ∀ a, ∀ᵐ z ∂μ, X a z ≤ M a z + B z)
    (v : ∀ᵐ z ∂μ, Continuous (fun a => X a z))
    {A : Set Ω} (e : ∀ᵐ z ∂μ, z ∈ A → ∃ a, 1 ≤ X a z) :
    μ.real A ≤ ∫ z, M b z + B z ∂μ := by
  have : Nonempty ι := ⟨b⟩
  have q : ∀ᵐ z ∂μ, 0 ≤ M b z + B z := by
    filter_upwards [n,p b] with z n p
    exact n.trans p
  have w : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← one_mul (μ.real A)]
  apply le_of_tendsto (w.mul_const (μ.real A))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c r

  let D (a : ι) := {z | c < X a z}
  have m (a : ι) : MeasurableSet[ℱ a] (D a) := measurableSet_lt measurable_const (d a)
  have y (a : ι) : ∀ᵐ z ∂μ, z ∈ D a → c ≤ M a z + B z := by
    filter_upwards [p a] with z u l
    exact le_trans (le_of_lt l) u
  apply le_trans _ (countable h k t q m y (denseSeq ι))
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (measure_ne_top μ _) (measure_mono_ae ?_)) r.1.le
  filter_upwards [e,v] with z u l i
  obtain ⟨a,o⟩ := u i
  obtain ⟨j,j'⟩ := (denseRange_denseSeq ι).exists_mem_open
    (isOpen_lt (continuous_const (y:=c)) l) ⟨a,r.2.trans_le o⟩
  exact mem_iUnion.mpr ⟨j,j'⟩

end Stopping

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
