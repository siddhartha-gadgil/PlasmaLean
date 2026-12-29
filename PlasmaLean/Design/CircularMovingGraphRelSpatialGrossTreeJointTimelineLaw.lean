/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimeline

/-! # A law with one outcome for each fusion history -/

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
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


def law (q : Helium s) : Measure Outcome :=
  (survivors s.joint).map Sum.inl + q.joint.map Sum.inr

theorem finite (q : Helium s) : IsFiniteMeasure (law q) := by
  have := s.alphaPaths.finite
  have := q.finite
  unfold law survivors
  infer_instance

theorem forget (q : Helium s) : MeasurePreserving prior (law q) s.joint := by
  refine ⟨prior_meas,?_⟩
  rw [law,Measure.map_add _ _ prior_meas,Measure.map_map prior_meas measurable_inl,
    Measure.map_map prior_meas measurable_inr,add_comm]
  change q.joint.map (Prod.fst ∘ Prod.snd) + (survivors s.joint).map id = _
  rw [Measure.map_id,q.complete]

theorem left_embed {B C : Type} [MeasurableSpace B] [MeasurableSpace C] :
    MeasurableEmbedding (Sum.inl : B → B ⊕ C) := by
  refine ⟨Sum.inl_injective,measurable_inl,?_⟩
  intro A a
  apply measurableSet_sum_iff.mpr
  simp [preimage,a]

theorem right_embed {B C : Type} [MeasurableSpace B] [MeasurableSpace C] :
    MeasurableEmbedding (Sum.inr : C → B ⊕ C) := by
  refine ⟨Sum.inr_injective,measurable_inr,?_⟩
  intro A a
  apply measurableSet_sum_iff.mpr
  simp [preimage,a]

def Centered (q : Helium s) (E : Set Outcome) (f : Outcome → ℝ) :=
  IntegrableOn f E (law q) ∧ (∫ z in E, f z ∂law q) = 0

theorem Centered.add (a : Centered q E f) (b : Centered q E g) :
    Centered q E (fun z => f z + g z) :=
  ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2,add_zero]⟩

theorem Centered.congr (a : Centered q E f) (b : f =ᵐ[(law q).restrict E] g) :
    Centered q E g := ⟨a.1.congr b,(integral_congr_ae b).symm.trans a.2⟩

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
