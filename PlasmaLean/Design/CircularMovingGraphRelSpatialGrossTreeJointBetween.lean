/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointBefore

/-! # Effect of a proposed stopping time inside a martingale increment -/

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


/-- For a cut within the observation window, subtract the old
remainder after the cut. The event in that correction is observable
at the proposed cut time. -/
theorem trial_between (r : State → ℝ) (X : ℝ → Book → ℝ) (a : Seen s A)
    {c : I} (k : s < c) (d : c ≤ v) (e : p.1 = c.val) (z : Piece) :
    children r (A.indicator (changeOn X s v)) (p,z) =
      A.indicator (changeOn X s v) z -
        (A ∩ Prod.mk p ⁻¹' accepts r).indicator (changeOn X c v) z := by
  have j : s.val < p.1 := e.symm ▸ (show s.val < c.val from k)
  by_cases l : (p,z) ∈ accepts r
  · have b : c.val ≤ z.2.2 := e.ge.trans l.1.2
    have f : changeOn X s v (earlier (p,z)) = changeOn X s v z - changeOn X c v z := by
      simp only [changeOn,earlier,e,min_eq_left (show s.val ≤ c.val from k.le),
        min_eq_left b,min_eq_left (j.le.trans l.1.2)]
      have w : c.val ≤ v.val := d
      rw [min_eq_right w]
      ring
    rw [accepted_children l,a.no_future j,add_zero]
    by_cases h : z ∈ A <;> simp [a.same_past j l,h,l,f]
  rw [rejected_children l]
  simp [l]

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
