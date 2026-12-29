/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovSum

/-! # The integrated angular form is a lower bound on every earlier event -/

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

/-- Right-anchor convergence forces the lower bound even after
conditioning on the entire earlier history. -/
theorem variance_lower (j : u ∈ tests y i) (h : a ≤ b) (m : MeasurableSet[observed a] V) :
    (∫ z in V, along (rateCov y i u u) (instant a) (instant b) z ∂P) ≤
      (∫ z in V, corrected u b z ^ 2 ∂P) - ∫ z in V, corrected u a z ^ 2 ∂P := by
  rw [← p.event_cov j (observed.le _ _ m)]
  obtain ⟨N,l,k⟩ := fine_mesh a b
  apply le_of_tendsto' ((p.rightRate_limit j _).comp l)
  intro n
  obtain ⟨⟨f,q,r⟩,⟨g,s,t⟩⟩ := k n
  have v := (tick_order q s).mp (r.le.trans (h.trans t.ge))
  have e := p.sum_lower j v s (V:=V) (by rwa [r])
  rw [r,t] at e
  exact e

theorem rate_accrual_int (j : u ∈ tests y i) (k : u' ∈ tests y i) (a : Stamp) :
    Integrable (accrual (rateCov y i u u') a) P := by
  obtain ⟨l,m⟩ := p.rate_regular j k
  exact (p.along_int l m 0 (instant a)).congr (p.accrual_eq _ _).symm

theorem rate_accrual_diff (j : u ∈ tests y i) (k : u' ∈ tests y i)
    (h : a ≤ b) (V : Set Book) :
    (∫ z in V, along (rateCov y i u u') (instant a) (instant b) z ∂P) =
      (∫ z in V, accrual (rateCov y i u u') b z ∂P) -
        ∫ z in V, accrual (rateCov y i u u') a z ∂P := by
  obtain ⟨l,m⟩ := p.rate_regular j k
  rw [← integral_sub (p.rate_accrual_int j k b).integrableOn (p.rate_accrual_int j k a).integrableOn]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [p.accrual_eq (rateCov y i u u') a,p.accrual_eq (rateCov y i u u') b,
    (p.path_int l m).1] with z e f v
  rw [e,f,along_add v (show 0 ≤ instant a from a.property.1) (instant_le.mpr h),add_sub_cancel_left]

/-- The upper bound at the two outer times uses the same physical
rate and the exact occupation law. -/
theorem variance_upper_full (j : u ∈ tests y i) :
    (∫ z, corrected u last z ^ 2 ∂P) - (∫ z, corrected u first z ^ 2 ∂P) ≤
      (∫ z, accrual (rateCov y i u u) last z ∂P) -
        ∫ z, accrual (rateCov y i u u) first z ∂P := by
  have k := p.variance_step j (first_le last) MeasurableSet.univ
  have d := p.rate_accrual_diff j j (first_le last) univ
  simp only [setIntegral_univ] at k d
  rw [← k,← d,instant_first,instant_last]
  have e := p.occupation_eq (p.rate_regular j j).1 (p.rate_regular j j).2 0 10
  rw [Measure.restrict_eq_self_of_ae_mem p.time] at e
  rw [← e]
  exact (p.variance_upper j).2

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
