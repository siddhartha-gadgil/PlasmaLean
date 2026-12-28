/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridWeighted

/-! # Projected integrable observables and exact occupation windows -/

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

/-- Insert the deterministic laboratory window on the phase coordinate. -/
def phaseWindow (r s : ℝ) (g : State → ℝ) := {z | z.1 ∈ Ioc r s}.indicator g

/-- Testing a window is testing the full measure with a time indicator. -/
theorem during_integral (Q : Measure Marked) (r s : ℝ) (g : State → ℝ) (w : Marked → ℝ) :
    (∫ z in during r s, w z * g z.2 ∂Q) = ∫ z, w z * phaseWindow r s g z.2 ∂Q := by
  rw [← integral_indicator (measurable_during r s)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z.2.1 ∈ Ioc r s <;>
    simp only [during,phaseWindow,indicator,mem_ofPred_eq,h,ite_true,ite_false,mul_zero]


namespace Refining
variable (p : Refining D y i A B X Y)
include p

/-- With its actual endpoint marginal, every bounded continuous history
observable may be multiplied by an integrable endpoint observable. -/
theorem endpoint_limit (a : Stamp) (w : BoundedContinuousFunction Book ℝ)
    {g : State → ℝ} (h : Integrable g (snapshot D y i (instant a))) :
    Tendsto (fun F => ∫ z, w z * g (z a) ∂(A F : Measure Book))
      (refinement : Filter (Finset Stamp)) (𝓝 (∫ z, w z * g (z a) ∂(X : Measure Book))) := by
  have := snapshot_finite (p.ledger ∅).regular y i (instant a)
  apply Transition.weak_projected w (continuous_apply _) h _ (p.marginal a) p.left
  filter_upwards [included a] with F j
  exact (p.ledger F).marginal _ j

/-- Weak convergence on a fixed deterministic window holds for every
integrable SI phase observable. No regularity in time is imposed here. -/
theorem marked_limit (r s : ℝ) (w : BoundedContinuousFunction Marked ℝ)
    {g : State → ℝ} (h : Integrable g (occupied D y i 0 10)) :
    Tendsto (fun F => ∫ z in during r s, w z * g z.2 ∂(B F : Measure Marked))
      (refinement : Filter (Finset Stamp))
      (𝓝 (∫ z in during r s, w z * g z.2 ∂(Y : Measure Marked))) := by
  have := occupied_finite (p.ledger ∅).regular y i 0 10
  simp only [during_integral]
  have k : Integrable (phaseWindow r s g) (occupied D y i 0 10) :=
    h.indicator (measurable_fst measurableSet_Ioc)
  exact Transition.weak_projected w continuous_snd k
    (Eventually.of_forall fun F => (p.ledger F).joint) p.joint p.right

end Refining

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
