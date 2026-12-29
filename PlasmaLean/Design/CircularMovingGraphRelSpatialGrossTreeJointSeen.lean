/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRounds

/-! # What the history of a restarted particle reveals at a fixed time -/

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


/-- Keep the parent filtration up to s and both labels, with the end
label censored at s. We only use this information for pieces already
born. In particular a random future split does not reveal its time. -/
def reveal (s : I) (z : Piece) : Piece := (z.1,z.2.1,min z.2.2 s.val)

@[instance_reducible] def past (s : I) : MeasurableSpace Piece :=
  MeasurableSpace.comap (reveal s)
    ((enlargedPast s).prod (inferInstance : MeasurableSpace (ℝ × ℝ)))

theorem revealed (s : I) :
    @Measurable _ _ (past s) ((enlargedPast s).prod inferInstance) (reveal s) :=
  Measurable.of_comap_le le_rfl

theorem parent (s : I) :
    @Measurable Piece Enlarged (past s) (enlargedPast s) Prod.fst :=
  (revealed s).fst

theorem start_meas (s : I) : Measurable[past s] (fun z : Piece => z.2.1) :=
  (revealed s).snd.fst

theorem censored (s : I) : Measurable[past s] (fun z : Piece => min z.2.2 s.val) :=
  (revealed s).snd.snd

theorem past_le (s : I) : past s ≤ (inferInstance : MeasurableSpace Piece) := by
  have f : @Measurable Piece Enlarged inferInstance (enlargedPast s) Prod.fst :=
    measurable_fst.mono le_rfl (enlargedPast.le s)
  exact (f.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.min measurable_const))).comap_le

theorem seen_travel (h : v ≤ s) : Measurable[enlargedPast s] (fun z : Enlarged => travel z.1 v.val) := by
  have f : @Measurable Enlarged Book (enlargedPast s) (available s) Prod.fst :=
    @measurable_fst _ _ (available s) (Stochastic.triplePast s)
  exact ((travel_adapted v).measurable.mono (available.mono h) le_rfl).comp f

/-- An event in the observable past of an already launched piece. -/
structure Seen (s : I) (A : Set Piece) : Prop where
  knows : MeasurableSet[past s] A
  begun : ∀ z ∈ A, z.2.1 ≤ s.val

theorem Seen.meas (h : Seen s A) : MeasurableSet A := past_le s _ h.knows

theorem Seen.saturated (h : Seen s A) {x z : Piece} (e : reveal s x = reveal s z) :
    x ∈ A ↔ z ∈ A := by
  obtain ⟨T,_,a⟩ := MeasurableSpace.measurableSet_comap.mp h.knows
  rw [← a,mem_preimage,mem_preimage,e]

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
