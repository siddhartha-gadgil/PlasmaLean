/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointBase

/-! # Each split preserves the population and adds its exact endpoint measure -/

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


theorem starts_whole (d : Regular D) (p : WeakSDE D y i F U) :
    Partition D y i F 0 (whole F) := by
  have := p.finite
  refine ⟨by unfold whole; infer_instance,?_,?_,fun _ => whole_phase p,?_,?_⟩
  · rw [whole,Measure.map_map measurable_fst initial_meas,
      show Prod.fst ∘ initial = id from rfl,Measure.map_id]
  · have h := duration d p.toProcess
    rw [← p.projection] at h
    rw [whole,ae_map_iff initial_meas.aemeasurable valid_meas]
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun _ e => ⟨le_rfl,e.2.1,le_rfl⟩
  · rw [(whole_endpoints d p).1,add_zero]
    exact p.entries
  rw [(whole_endpoints d p).2,add_zero]
  exact p.removals

theorem Partition.step {C : Measure State} (h : Partition D y i F C μ)
    (d : Regular D) (m : Measurable r) (b : ∀ x, r x ≤ 3) :
    Partition D y i F (C + ENNReal.ofReal (1/30) • weight (occupied D y i 0 10) r)
      (bisect r μ) := by
  have := h.finite
  have j := crossing_rate m b d h.phase
  refine ⟨inferInstance,(bisect_ac m).trans h.supported,bisect_valid m h.lengths,?_,?_,?_⟩
  · intro t ht
    rw [phase_at,alive_bisect m,← phase_at,h.phase t ht]
  · rw [bisect_launch m,h.starts,j,add_assoc]
  rw [bisect_finish m,h.exits,j,add_assoc]

def rounds (r : State → ℝ) (μ : Measure Piece) : ℕ → Measure Piece
  | 0 => μ
  | n+1 => bisect r (rounds r μ n)

theorem partition_n (d : Regular D) (p : WeakSDE D y i F U)
    (m : Measurable r) (b : ∀ x, r x ≤ 3) (n : ℕ) :
    Partition D y i F (ENNReal.ofReal (n/30) • weight (occupied D y i 0 10) r)
      (rounds r (whole F) n) := by
  induction n with
  | zero => simpa [rounds] using starts_whole d p
  | succ n h =>
    rw [rounds,Nat.cast_succ,add_div,ENNReal.ofReal_add (by positivity) (by positivity),add_smul]
    exact h.step d m b

/-- Thirty stages implement the full missing intensity. No reaction
or conversion is represented by an empty time interval. -/
theorem partition_all (d : Regular D) (p : WeakSDE D y i F U)
    (m : Measurable r) (b : ∀ x, r x ≤ 3) :
    Partition D y i F (weight (occupied D y i 0 10) r) (rounds r (whole F) 30) := by
  simpa only [show ENNReal.ofReal (((30:ℕ):ℝ)/30) = 1 from by norm_num,one_smul]
    using partition_n d p m b 30

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
