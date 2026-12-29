/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovLower

/-! # Exact covariance of the conditional martingale increments on the dense clock -/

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

def paidSquare (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (a : Stamp) (z : Book) :=
  corrected u a z ^ 2 - accrual (rateCov y i u u) a z

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem paid_int (j : u ∈ tests y i) (a : Stamp) : Integrable (paidSquare y i u a) P :=
  (p.corrected_two j a).integrable_sq.sub (p.rate_accrual_int j j a)

theorem paid_event (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in V, paidSquare y i u a z ∂P) ≤ ∫ z in V, paidSquare y i u b z ∂P := by
  have l := p.variance_lower j h m
  rw [p.rate_accrual_diff j j h V] at l
  unfold paidSquare
  rw [integral_sub (p.corrected_two j a).integrable_sq.integrableOn
    (p.rate_accrual_int j j a).integrableOn,
    integral_sub (p.corrected_two j b).integrable_sq.integrableOn (p.rate_accrual_int j j b).integrableOn]
  linarith only [l]

/-- The total expectation has nowhere to increase. Applying the
conditional lower bound to the complementary event forces equality. -/
theorem paid_equal (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in V, paidSquare y i u a z ∂P) = ∫ z in V, paidSquare y i u b z ∂P := by
  have l := p.paid_event j (first_le a) MeasurableSet.univ
  have r := p.paid_event j (le_last b) MeasurableSet.univ
  have e : (∫ z, paidSquare y i u last z ∂P) ≤ ∫ z, paidSquare y i u first z ∂P := by
    unfold paidSquare
    rw [integral_sub (p.corrected_two j last).integrable_sq (p.rate_accrual_int j j last),
      integral_sub (p.corrected_two j first).integrable_sq (p.rate_accrual_int j j first)]
    linarith only [p.variance_upper_full j]
  simp only [setIntegral_univ] at l r
  have k := p.paid_event j h m.compl
  rw [setIntegral_compl (observed.le _ _ m) (p.paid_int j a),
    setIntegral_compl (observed.le _ _ m) (p.paid_int j b)] at k
  exact le_antisymm (p.paid_event j h m) (by linarith only [e,l,r,k])

theorem variance_exact (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in V, (corrected u b z - corrected u a z)^2 ∂P) =
      ∫ z in V, along (rateCov y i u u) (instant a) (instant b) z ∂P := by
  have k := p.paid_equal j h m
  unfold paidSquare at k
  rw [integral_sub (p.corrected_two j a).integrable_sq.integrableOn
    (p.rate_accrual_int j j a).integrableOn,
    integral_sub (p.corrected_two j b).integrable_sq.integrableOn
      (p.rate_accrual_int j j b).integrableOn] at k
  rw [p.variance_step j h m,p.rate_accrual_diff j j h]
  linarith only [k]

theorem square_martingale (j : u ∈ tests y i) :
    Martingale (paidSquare y i u) observed P := by
  have := p.finite
  have h : StronglyAdapted observed (paidSquare y i u) := by
    intro a
    have e := p.corrected_adapted j a
    exact (e.measurable.pow measurable_const).stronglyMeasurable.sub
      (((along_meas (p.rate_regular j j).1 0 (instant a)).comp (through_known a)).stronglyMeasurable)
  refine ⟨h,?_⟩
  intro a b v
  apply Filter.EventuallyEq.symm
  exact ae_eq_condExp_of_forall_setIntegral_eq (observed.le a) (p.paid_int j b)
    (fun _ _ _ => (p.paid_int j a).integrableOn)
    (fun _ m _ => p.paid_equal j v m) (h a).aestronglyMeasurable

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
