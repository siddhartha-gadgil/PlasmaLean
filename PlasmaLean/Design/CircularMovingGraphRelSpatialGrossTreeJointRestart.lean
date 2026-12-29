/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCompensated

/-! # Stopped kinetic identities for full and post-initial segment laws -/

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


/-- The conditional identities include the censored endpoint, the
start label and the whole past of the driving realization. -/
structure Restarted (y : SI.System W) (i : Fin 4) (U : Fin 3 → I → Enlarged → ℝ)
    (μ : Measure Piece) : Prop where
  gaussian : Fresh μ U
  tests : ∀ u ∈ Kinetic.tests y i, ∀ s v : I, s ≤ v → ∀ A, Seen s A →
    ZeroMean μ A (changeOn (compensatedAt u) s v)
  physical : ∀ j : Fin 3, ∀ s v : I, s ≤ v → ∀ A, Seen s A →
    ZeroMean μ A (stoppedNoise y i j s v) ∧ ZeroMean μ A (residualMotion y i j s v)

theorem restarted (d : Regular D) (p : WeakSDE D y i F U)
    (m : Measurable r) (b : ∀ x, r x ≤ 3) (n : ℕ) :
    Restarted y i U (rounds r (whole F) n) := by
  refine ⟨fresh d p m n,?_,fun j _ _ k a e => stopped_drift d p m b n j k e⟩
  intro u j s v k A a
  obtain ⟨e,t⟩ := stopped_tests d p m b n j
  exact ⟨(e s v).integrableOn,t s v k A a⟩

/-- Positive start is itself observable on every launched piece. -/
def post := {z : Piece | 0 < z.2.1}

theorem Seen.post (a : Seen s A) : Seen s (A ∩ Renewal.post) :=
  ⟨a.knows.inter (measurableSet_lt measurable_const (start_meas s)),
    fun z h => a.begun z h.1⟩

theorem Restarted.post (u : Restarted y i U μ) :
    Restarted y i U (μ.restrict Renewal.post) := by
  constructor
  · intro s v j A h
    rw [Measure.restrict_restrict h.meas,Measure.restrict_apply h.meas]
    exact u.gaussian s v j _ h.post
  · intro w j s v k A a
    unfold ZeroMean IntegrableOn
    rw [Measure.restrict_restrict a.meas]
    exact u.tests w j s v k _ a.post
  intro j s v k A a
  unfold ZeroMean IntegrableOn
  rw [Measure.restrict_restrict a.meas]
  exact u.physical j s v k _ a.post

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
