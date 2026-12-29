/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovProduct

/-! # Exact conditional covariance on arbitrary earlier events -/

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

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem real_add (j : u ∈ tests y i) (k : u' ∈ tests y i) :
    ∀ᵐ z ∂P, ∀ v : I, realCorrected (u+u') v z =
      realCorrected u v z + realCorrected u' v z := by
  filter_upwards [p.real_value ((tests y i).add_mem j k),p.real_value j,p.real_value k,
    p.corrected_sum j k] with z a b c d
  intro v
  rw [a.1,b.1,c.1,d]

/-- Eventwise conditional covariance, including arbitrary real endpoint
times and arbitrary signed pairs of smooth kinetic observables. -/
theorem covariance_exact (j : u ∈ tests y i) (k : u' ∈ tests y i)
    (h : v ≤ w) (m : MeasurableSet[available v] V) :
    (∫ z in V, (realCorrected u w z - realCorrected u v z) *
      (realCorrected u' w z - realCorrected u' v z) ∂P) =
      ∫ z in V, along (rateCov y i u u') v.val w.val z ∂P := by
  let d := fun t z => realCorrected t w z - realCorrected t v z
  let f := fun t s => along (rateCov y i t s) v.val w.val
  have b {t : Transition.Jet State} (q : t ∈ tests y i) : MemLp (d t) 2 (P.restrict V) :=
    ((p.real_two q w).sub (p.real_two q v)).restrict V
  have a {t s : Transition.Jet State} (q : t ∈ tests y i) (l : s ∈ tests y i) :
      Integrable (f t s) (P.restrict V) :=
    (p.along_int (p.rate_regular q l).1 (p.rate_regular q l).2 _ _).restrict
  have e : (fun z => d (u+u') z ^ 2) =ᵐ[P.restrict V]
      fun z => d u z ^ 2 + d u' z ^ 2 + 2 * (d u z * d u' z) := by
    filter_upwards [ae_restrict_of_ae (p.real_add j k)] with z r
    unfold d
    rw [r w,r v]
    ring
  have l : f (u+u') (u+u') =ᵐ[P.restrict V]
      fun z => f u u z + f u' u' z + 2 * f u u' z :=
    ae_restrict_of_ae ((p.rate_sum j k).mono fun _ r => r _ _)
  have r : (∫ z in V, d (u+u') z ^ 2 ∂P) = ∫ z in V, f (u+u') (u+u') z ∂P :=
    p.propagated_variance ((tests y i).add_mem j k) h m
  have q : Integrable (fun z => d u z * d u' z) (P.restrict V) :=
    (b j).integrable_mul (b k)
  rw [integral_congr_ae e,integral_congr_ae l,
    integral_add_twice (b j).integrable_sq (b k).integrable_sq q,
    integral_add_twice (a j j) (a k k) (a j k)] at r
  unfold d f at r
  linarith only [r,p.propagated_variance j h m,p.propagated_variance k h m]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
