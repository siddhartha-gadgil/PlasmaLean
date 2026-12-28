/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDomination

/-! # The deterministic duration bound survives dense observation limits -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {S : Set Stamp} {A : Finset Stamp → FiniteMeasure Book}
    {B : Finset Stamp → FiniteMeasure Marked} {X : FiniteMeasure Book} {Y : FiniteMeasure Marked}

/-- Law on histories weighted by their occupation of a laboratory window. -/
def spent (r s : ℝ) (Y : FiniteMeasure Marked) : FiniteMeasure Book :=
  ⟨((Y : Measure Marked).restrict (during r s)).map Prod.fst,inferInstance⟩

/-- Integrals against the occupation projection are marked window integrals. -/
theorem integral_spent (r s : ℝ) (Y : FiniteMeasure Marked)
    (w : BoundedContinuousFunction Book ℝ) :
    (∫ z, w z ∂(spent r s Y : Measure Book)) =
      ∫ z in during r s, w z.1 * 1 ∂(Y : Measure Marked) := by
  simp only [mul_one,spent]
  exact integral_map measurable_fst.aemeasurable w.continuous.aestronglyMeasurable

namespace Refining
variable (p : Refining D y i A B X Y)
include p

/-- The window projections converge weakly despite the time indicator. -/
theorem spent_limit (r s : ℝ) :
    Tendsto (fun F => spent r s (B F)) (refinement : Filter (Finset Stamp))
      (𝓝 (spent r s Y)) := by
  have := occupied_finite (p.ledger ∅).regular y i 0 10
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro w
  simp only [integral_spent]
  exact p.marked_limit r s (w.compContinuous ⟨Prod.fst,continuous_fst⟩) (integrable_const 1)

/-- On each interval the limiting occupation charges a history event at
most for the elapsed time multiplied by its mass under the history law. -/
theorem budget (h : a ≤ b) :
    ((Y : Measure Marked).restrict (during (instant a) (instant b))).map Prod.fst ≤
      ENNReal.ofReal (instant b - instant a) • (X : Measure Book) := by
  let c : ℝ≥0 := ⟨instant b - instant a,sub_nonneg.mpr (instant_le.mpr h)⟩
  have eq (M : FiniteMeasure Book) :
      ENNReal.ofReal (instant b - instant a) • (M : Measure Book) =
        ((c • M : FiniteMeasure Book) : Measure Book) := by
    rw [FiniteMeasure.toMeasure_smul,ENNReal.ofReal_eq_coe_nnreal
      (sub_nonneg.mpr (instant_le.mpr h)),Measure.coe_nnreal_smul]
    rfl
  rw [eq]
  have v : Tendsto (fun F => c • A F) (refinement : Filter (Finset Stamp)) (𝓝 (c • X)) :=
    p.left.const_smul c
  apply Transition.weak_le (C:=c * (snapshot D y i 0 univ).toNNReal)
    (vault_compact (p.ledger ∅).regular y i) _ _ v (p.spent_limit (instant a) (instant b))
  · filter_upwards with F
    constructor
    · change (c • A F) univ ≤ _
      rw [smul_apply,smul_eq_mul]
      exact le_of_eq (congrArg (fun r => c * ENNReal.toNNReal r) (p.ledger F).mass)
    rw [← eq,ae_iff,smul_apply,ae_iff.mp (p.ledger F).support,smul_zero]
  filter_upwards [included a,included b] with F j k
  rw [← eq]
  exact (p.ledger F).budget _ j _ k h

end Refining

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
