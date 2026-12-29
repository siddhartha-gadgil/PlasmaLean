/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointChildren

/-! # Past conditioning after a randomized subdivision -/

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


/-- The conditional probability of a future event B, on every
observable event of a piece already launched by s, is the number q.
This definition works for a finite, unnormalized population. -/
def Predict (μ : Measure Piece) (s : I) (B : Set Enlarged) (q : ℝ≥0∞) :=
  ∀ A, Seen s A → μ (A ∩ Prod.fst ⁻¹' B) = μ A * q

theorem Predict.step [IsFiniteMeasure μ] (h : Predict μ s B q)
    (m : Measurable r) (k : MeasurableSet B) (n : q ≠ ⊤) :
    Predict (bisect r μ) s B q := by
  intro A a
  rw [bisect_apply m (a.meas.inter (measurable_fst k)),bisect_apply m a.meas,
    add_mul,← lintegral_mul_const' q _ n,← lintegral_mul_const' q _ n]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [proposal_pos] with p hp
    rw [head_and,h _ (a.head m hp)]
  apply lintegral_congr_ae
  filter_upwards [proposal_pos] with p hp
  rw [tail_and,h _ (a.tail m hp)]

theorem Predict.iterate [IsFiniteMeasure μ] (h : Predict μ s B q)
    (m : Measurable r) (k : MeasurableSet B) (n : q ≠ ⊤) (a : ℕ) :
    Predict (rounds r μ a) s B q := by
  have f (j : ℕ) : IsFiniteMeasure (rounds r μ j) := by
    induction j with
    | zero => exact ‹IsFiniteMeasure μ›
    | succ j ih => rw [rounds]; infer_instance
  induction a with
  | zero => exact h
  | succ j ih =>
    have := f j
    exact ih.step m k n

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
