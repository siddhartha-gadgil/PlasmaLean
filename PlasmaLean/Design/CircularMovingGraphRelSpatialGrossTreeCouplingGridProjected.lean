/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRefine

/-! # All dense observation marginals and causal constraints in one weak limit -/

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

namespace Refining
variable (p : Refining D y i A B X Y)
include p

/-- Every deterministic clock has its prescribed augmented phase law. -/
theorem marginal (a : Stamp) :
    (X : Measure Book).map (fun z => z a) = snapshot D y i (instant a) := by
  apply Transition.weak_map (continuous_apply _) _ p.left
  filter_upwards [included a] with F h
  exact (p.ledger F).marginal a h

/-- The joint occupation in the limit has exactly the SI occupation
on its phase coordinate. -/
theorem joint : (Y : Measure Marked).map Prod.snd = occupied D y i 0 10 :=
  Transition.weak_map continuous_snd (Eventually.of_forall fun F => (p.ledger F).joint) p.right

/-- Every clock lies inside the fixed support simultaneously. -/
theorem inside : ∀ᵐ w ∂(X : Measure Book), ∀ a, w a ∈ chamber D y i 0 10 := by
  rw [ae_all_iff]
  intro a
  have h := snapshot_inside (p.ledger ∅).regular y i (show instant a ∈ I from a.property)
  rw [← p.marginal a] at h
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h

/-- The causal support passes to the limit for each ordered pair of
observation times by weak compactness on its closed constraint set. -/
theorem pairs (h : a ≤ b) :
    ∀ᵐ w ∂(X : Measure Book), feasible (instant a) (instant b) (w a) (w b) := by
  let U := {w : Book | feasible (instant a) (instant b) (w a) (w b)}
  have r : Continuous (fun z : Book => (z a,z b)) :=
    (continuous_apply a).prodMk (continuous_apply b)
  have k : IsClosed U := (feasible_closed (instant a) (instant b)).preimage r
  have q : ∀ᵐ w ∂(X : Measure Book), w ∈ vault D y i ∩ U := by
    apply Transition.weak_support (C:=(snapshot D y i 0 univ).toNNReal)
      ((vault_compact (p.ledger ∅).regular y i).inter_right k) _ p.left
    filter_upwards [included a,included b] with F j l
    exact ⟨le_of_eq (congrArg ENNReal.toNNReal (p.ledger F).mass),
      (p.ledger F).support.and ((p.ledger F).pairs a j b l h)⟩
  filter_upwards [q] with w e
  exact e.2

end Refining

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
