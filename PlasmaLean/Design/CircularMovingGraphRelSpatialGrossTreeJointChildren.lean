/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFirstChild

/-! # Integration over deterministic proposals, without future conditioning -/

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


theorem proposal_pos : ∀ᵐ p ∂proposals, 0 ≤ p.1 := by
  unfold proposals
  apply Measure.ae_smul_measure
  have h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ e => e.1.le
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem bisect_apply [IsFiniteMeasure μ] (m : Measurable r) (a : MeasurableSet A) :
    bisect r μ A =
      (∫⁻ p, μ (Prod.mk p ⁻¹' headTrial r A) ∂proposals) +
        ∫⁻ p, μ (Prod.mk p ⁻¹' tailTrial r A) ∂proposals := by
  have k : Disjoint (Prod.snd ⁻¹' A ∩ (accepts r)ᶜ) (earlier ⁻¹' A ∩ accepts r) :=
    disjoint_left.mpr (fun _ e j => e.2 j.2)
  rw [← Measure.prod_apply (head_meas m a),← Measure.prod_apply (tail_meas m a),
    headTrial,tailTrial,measure_union k ((earlier_meas a).inter (accepts_meas m)),bisect,
    add_apply,add_apply,Measure.map_apply measurable_snd a,Measure.map_apply earlier_meas a,
    Measure.map_apply later_meas a,rejected,accepted,Measure.restrict_apply (measurable_snd a),
    Measure.restrict_apply (earlier_meas a),Measure.restrict_apply (later_meas a)]

theorem head_and (r : State → ℝ) (A : Set Piece) (B : Set Enlarged) (p : Proposal) :
    Prod.mk p ⁻¹' headTrial r (A ∩ Prod.fst ⁻¹' B) =
      (Prod.mk p ⁻¹' headTrial r A) ∩ Prod.fst ⁻¹' B := by
  ext z
  change (z ∈ A ∧ z.1 ∈ B) ∧ (p,z) ∉ accepts r ∨
    (earlier (p,z) ∈ A ∧ z.1 ∈ B) ∧ (p,z) ∈ accepts r ↔
    (z ∈ A ∧ (p,z) ∉ accepts r ∨ earlier (p,z) ∈ A ∧ (p,z) ∈ accepts r) ∧ z.1 ∈ B
  exact ⟨fun h => h.elim (fun j => ⟨.inl ⟨j.1.1,j.2⟩,j.1.2⟩)
    (fun j => ⟨.inr ⟨j.1.1,j.2⟩,j.1.2⟩),fun h =>
      h.1.elim (fun j => .inl ⟨⟨j.1,h.2⟩,j.2⟩) (fun j => .inr ⟨⟨j.1,h.2⟩,j.2⟩)⟩

theorem tail_and (r : State → ℝ) (A : Set Piece) (B : Set Enlarged) (p : Proposal) :
    Prod.mk p ⁻¹' tailTrial r (A ∩ Prod.fst ⁻¹' B) =
      (Prod.mk p ⁻¹' tailTrial r A) ∩ Prod.fst ⁻¹' B := by
  ext z
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
