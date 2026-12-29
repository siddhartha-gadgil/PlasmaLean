/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductEnlarge

/-! # Adding exactly the missing covariance from the independent Wiener coordinates -/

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
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic

theorem missing_product (κ : ℝ) (j k : Fin 3) (z : Enlarged × ℝ) :
    ∑ l, missing κ j l z * missing κ k l z = missing κ j k z := by
  by_cases h : (z.1.1,z.2) ∈ liveSet
  · simp only [missing,activeProjector,enlargedRate,activeRate,Set.indicator_of_mem h,
      Function.comp_apply,tangentMatrix]
    exact complement_product κ _ j k
  simp [missing,activeProjector,enlargedRate,activeRate,h]

def Fills (P : Measure Book) (κ : ℝ) (j : Fin 3) (X : I → Enlarged → ℝ) :=
  Row (labClock (enlargedLaw P)) enlargedPast auxiliary (missing κ j) X

theorem Ledger.fill_exists (p : Ledger D y i univ P Q) (κ : ℝ) (j : Fin 3) :
    ∃ X, Fills P κ j X := by
  have := p.finite
  exact row_exists (fun k => auxiliary_bracket P k k)
    (fun k => ((p.live_projection κ j k).left triplePast).offset (if j = k then 1 else 0))

variable [IsFiniteMeasure P] {U V : I → Enlarged → ℝ}

theorem Fills.aux (d : Fills P κ j U) (k : Fin 3) :
    Covariation (labClock (enlargedLaw P)) enlargedPast (auxiliary k) U (missing κ j k) := by
  apply ((Row.covariation d (fun l => auxiliary_bracket P l k)).flip).congr
  exact Eventually.of_forall fun _ => by simp

theorem Fills.orthogonal (d : Fills P κ j U)
    {X : I → Book → ℝ} (p : SquareMartingale available P X) :
    Covariation (labClock (enlargedLaw P)) enlargedPast U (original X) 0 := by
  apply (Row.covariation d (auxiliary_orthogonal p)).congr
  exact Eventually.of_forall fun _ => by simp

theorem Fills.pair (d : Fills P κ j U) (e : Fills P κ k V) :
    Covariation (labClock (enlargedLaw P)) enlargedPast U V (missing κ j k) := by
  apply (Row.covariation d e.aux).congr
  exact Eventually.of_forall (missing_product κ j k)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
