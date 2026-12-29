/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFixed

/-! # The stopped kinetic generator is centered after every split -/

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


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


theorem whole_centered (d : Regular D) (p : WeakSDE D y i F U) (a : u ∈ tests y i) :
    Centered (whole F) (compensatedAt u) := by
  intro s v j A h
  have := p.finite
  obtain ⟨T,e,m⟩ := h.initial_past d p
  rw [whole,Measure.restrict_map initial_meas h.meas,Measure.restrict_congr_set m,
    integral_map initial_meas.aemeasurable (change_meas (test_joint d a) s v).aestronglyMeasurable]
  have z := lift_center (p.toProcess.equation u a).1 j e
  refine Eq.trans (integral_congr_ae ?_) z
  have k := test_stopped d p.toProcess a
  rw [← p.projection] at k
  filter_upwards [ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable k)] with x q
  exact congrArg₂ (· - ·) (q v) (q s)

/-- Every deterministic pair of times and every observed event on
the launched pieces gives a stopped martingale test. -/
theorem stopped_tests (d : Regular D) (p : WeakSDE D y i F U)
    (m : Measurable r) (b : ∀ x, r x ≤ 3) (n : ℕ) (a : u ∈ tests y i) :
    Fluctuation (rounds r (whole F) n) (compensatedAt u) ∧
      Centered (rounds r (whole F) n) (compensatedAt u) := by
  have l := test_joint d a
  have k := (test_envelope d p.toProcess a).control l d p m b
  refine ⟨k n,?_⟩
  induction n with
  | zero => exact whole_centered d p a
  | succ n h =>
    have := (partition_n d p m b n).finite
    exact h.step (k n) (k (n+1)) m l

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
