/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoCell

/-! # Exact mean-square error of every stopped momentum sum -/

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
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

def itoPartial (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ)
    (n : ℕ) (v : I) (k : ℕ) : Book → ℝ :=
  ∑ a ∈ Finset.range k, itoStep y i G (clipTick v n a) (clipTick v n (a+1))

def itoSum (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ) (n : ℕ) (v : I) :=
  itoPartial y i G n v (10*(n+1))

theorem Ledger.ito_accumulated (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) (v : I) {k : ℕ} (h : k ≤ 10*(n+1)) :
    Accumulated P Q (clipTick v n k)
      (increment u clockZero (clipTick v n k) - itoPartial y i G n v k)
      (residual y i u G (leftMark n)) := by
  induction k with
  | zero =>
    simpa [itoPartial,increment] using
      Accumulated.start P Q (residual y i u G (leftMark n))
  | succ k ih =>
    have a := p.accumulate b (clip_step v h) (ih (Nat.le_of_succ_le h))
      (p.ito_cell j d _ _) (p.residual_int m b j d n) (by
        intro z t l
        simp only [residual,clip_mark v h t])
    convert a using 1
    rw [itoPartial,Finset.sum_range_succ,itoPartial,increment,increment,increment]
    abel

theorem Ledger.ito_isometry (p : Ledger D y i univ P Q)
    (m : Measurable (frequency y i)) (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖)
    (j : u ∈ tests y i) (d : AngularGradient u G) (n : ℕ) (v : I) :
    Accumulated P Q v (increment u clockZero v - itoSum y i G n v)
      (residual y i u G (leftMark n)) := by
  simpa only [clip_end,itoSum] using p.ito_accumulated m b j d v (n:=n) le_rfl

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
