/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSeen

/-! # A past proposal involves only the observed state and interval labels -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


theorem prior_trial (m : Measurable r) (j : 0 ≤ p.1) (k : p.1 ≤ s.val) :
    MeasurableSet[past s] (Prod.mk p ⁻¹' accepts r) := by
  let t : I := ⟨p.1,j,k.trans s.property.2⟩
  have a : Measurable[past s] (fun z : Piece => r (atTime p.1 z)) :=
    m.comp ((seen_travel (s:=s) (v:=t) k).comp (parent s))
  have b : MeasurableSet[past s] {z : Piece | p.1 ≤ z.2.2} := by
    have e : {z : Piece | p.1 ≤ z.2.2} = {z | p.1 ≤ min z.2.2 s.val} := by
      ext z
      change p.1 ≤ z.2.2 ↔ p.1 ≤ min z.2.2 s.val
      exact ⟨fun h => le_min h k,fun h => h.trans (min_le_left _ _)⟩
    rw [e]
    exact measurableSet_le measurable_const (censored s)
  exact ((measurableSet_le (start_meas s) (show Measurable[past s] (fun _ : Piece => p.1) from measurable_const)).inter b).inter
    (measurableSet_le (show Measurable[past s] (fun _ : Piece => p.2) from measurable_const) a)

theorem Seen.early (h : Seen s A) (p : Proposal) :
    MeasurableSet[past s] {z : Piece | earlier (p,z) ∈ A} := by
  obtain ⟨T,e,a⟩ := MeasurableSpace.measurableSet_comap.mp h.knows
  rw [← a]
  exact ((parent s).prodMk ((start_meas s).prodMk
    (show Measurable[past s] (fun _ : Piece => min p.1 s.val) from measurable_const))) e

theorem Seen.late (h : Seen s A) (p : Proposal) :
    MeasurableSet[past s] {z : Piece | later (p,z) ∈ A} := by
  obtain ⟨T,e,a⟩ := MeasurableSpace.measurableSet_comap.mp h.knows
  rw [← a]
  exact ((parent s).prodMk ((show Measurable[past s] (fun _ : Piece => p.1) from
    measurable_const).prodMk (censored s))) e

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
