/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointObservation

/-! # Effect of a proposal before or after conditioning -/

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


/-- An earlier cut leaves only the later child's increment. -/
theorem trial_before (r : State → ℝ) (X : ℝ → Book → ℝ) (A : Set Piece)
    (j : s ≤ v) (k : p.1 ≤ s.val) (z : Piece) :
    children r (A.indicator (changeOn X s v)) (p,z) =
      (A ∩ (Prod.mk p ⁻¹' accepts r)ᶜ).indicator (changeOn X s v) z +
        (Prod.mk p ⁻¹' tailTrial r A).indicator (changeOn X s v) z := by
  by_cases e : (p,z) ∈ accepts r
  · have a : changeOn X s v (earlier (p,z)) = 0 := by
      simp only [changeOn,earlier,min_eq_right k,min_eq_right (k.trans j),sub_self]
    have l : changeOn X s v (later (p,z)) = changeOn X s v z := rfl
    rw [accepted_children e]
    by_cases h : earlier (p,z) ∈ A <;> by_cases b : later (p,z) ∈ A <;>
      simp [e,h,b,tailTrial,a,l]
  rw [rejected_children e]
  by_cases h : z ∈ A <;> simp [e,h,tailTrial]

theorem Seen.no_future (a : Seen s A) {z : Piece} (k : s.val < p.1) (f : Piece → ℝ) :
    A.indicator f (later (p,z)) = 0 :=
  indicator_of_notMem (fun h => k.not_ge (a.begun (later (p,z)) h)) _

theorem Seen.same_past (a : Seen s A) {z : Piece} (k : s.val < p.1)
    (e : (p,z) ∈ accepts r) : earlier (p,z) ∈ A ↔ z ∈ A := by
  apply a.saturated
  have l : s.val ≤ z.2.2 := k.le.trans e.1.2
  simp [reveal,earlier,min_eq_right k.le,min_eq_right l]

/-- A proposed split strictly after the observation window has no
effect on any event or increment in the window. -/
theorem trial_after (r : State → ℝ) (X : ℝ → Book → ℝ) (a : Seen s A)
    (j : s ≤ v) (k : v.val < p.1) (z : Piece) :
    children r (A.indicator (changeOn X s v)) (p,z) =
      A.indicator (changeOn X s v) z := by
  by_cases e : (p,z) ∈ accepts r
  · have l : s.val < p.1 := lt_of_le_of_lt j k
    have o : v.val ≤ z.2.2 := k.le.trans e.1.2
    have h : changeOn X s v (earlier (p,z)) = changeOn X s v z := by
      simp only [changeOn,earlier,min_eq_left k.le,min_eq_left l.le,
        min_eq_left o,min_eq_left (l.le.trans e.1.2)]
    rw [accepted_children e,a.no_future l,add_zero]
    by_cases b : z ∈ A <;> simp [a.same_past l e,h,b]
  exact rejected_children e _

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
