/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeMicroscopic

/-! # A common conull set for all Borel observations -/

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


open MeasurableSpace
variable {X T : Type} [MeasurableSpace X] [CountablyGenerated X] [MeasurableSpace T]
    {σ : Measure T} {m n : T → Measure X}

def cylinder (X : Type) [MeasurableSpace X] [CountablyGenerated X] (s : Finset ℕ) : Set X :=
  ⋂ j ∈ s, natGeneratingSequence X j

theorem cylinder_meas (s : Finset ℕ) : MeasurableSet (cylinder X s) :=
  MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_natGeneratingSequence j

theorem cylinder_pi : IsPiSystem (range (cylinder X)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨u,rfl⟩ _
  refine ⟨s ∪ u,?_⟩
  ext x
  simp [cylinder]
  exact ⟨fun e => ⟨fun j k => e j (Or.inl k),fun j k => e j (Or.inr k)⟩,
    fun e j k => k.elim (e.1 j) (e.2 j)⟩

theorem cylinder_generates : ‹MeasurableSpace X› = generateFrom (range (cylinder X)) := by
  apply le_antisymm
  · refine le_trans (generateFrom_natGeneratingSequence X).symm.le (generateFrom_mono ?_)
    rintro _ ⟨j,rfl⟩
    exact ⟨{j},by simp [cylinder]⟩
  apply generateFrom_le
  rintro _ ⟨s,rfl⟩
  exact cylinder_meas _

theorem ae_measures [∀ t, IsFiniteMeasure (m t)]
    (h : ∀ A : Set X, MeasurableSet A → ∀ᵐ t ∂σ, m t A = n t A) :
    ∀ᵐ t ∂σ, m t = n t := by
  filter_upwards [ae_all_iff.mpr (fun s => h _ (cylinder_meas s))] with t b
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) cylinder_generates
    cylinder_pi (by ext x; simp) (fun _ => ⟨∅,by simp [cylinder]⟩)
    (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨s,rfl⟩
  exact b s

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
