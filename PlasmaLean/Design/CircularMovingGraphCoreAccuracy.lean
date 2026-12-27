/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreClose
public import PlasmaLean.Design.CircularMovingGraphCoreJets

/-! # Arbitrary finite interior accuracy from trace neighborhoods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

open CoilControl.Newtonian

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

def InteriorAccuracy (B F : Space → Space) (S : Set Space) (n : ℕ) (ε : ℝ) :=
  (∀ y ∈ S, ‖F y - B y‖ < ε ∧ ‖fderiv ℝ F y - fderiv ℝ B y‖ < ε) ∧
  ∀ k ≤ n, ∀ y ∈ S, ‖iteratedFDeriv ℝ k F y - iteratedFDeriv ℝ k B y‖ < ε

theorem ReferenceStack.prepare_core (r : ReferenceStack i o l μ p q U V D)
    {S : Set Space} (cp : IsCompact S) (sub : S ⊆ core i.R i.z)
    (n : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ (T : Set Space) (E : Set TraceTuple), IsCompact T ∧ T ⊆ core i.R i.z ∧
      NearTraces i o E ∧
      ∀ x ∈ E, ∀ {K : Set Space} {m : ℕ} {j : CoilControl.Jet K m}
        {b d e : Plane → Space} (v : TraceVacuum l j (evaluated x.2.1) b d e)
        {Ψ : Space ≃ₜ Space}, RegularMove Ψ → EqOn Ψ id T →
        (∀ z, Ψ (i.toTestFace.map z) = Forms.torusMap v.R v.z z) →
        Ψ '' core i.R i.z = core v.R v.z →
        Forms.torusMap v.R v.z = i.chart (synthesis 19 x.1.1) →
        S ⊆ core v.R v.z ∧ VacuumField (core v.R v.z) v.F ∧
          InteriorAccuracy (l • i.X) v.F S n ε := by
  have base := (r.vi.smul l).mono r.dom.oi (subset_closure.trans r.dom.first)
  obtain ⟨A,ca,sa,ia,α,pa,ha⟩ := core_jets base cp sub n pe
  obtain ⟨B,cb,sb,ib,β,pb,hb⟩ := core_first base cp sub pe
  have st := union_subset sa sb
  refine ⟨A ∪ B,_,ca.union cb,st,r.near_core (ca.union cb) st (lt_min pa pb),?_⟩
  intro x hx K m j b d e v Ψ reg fix chart im eq
  have inc : A ∪ B ⊆ core v.R v.z := by
    rw [← im]
    exact fun y hy => ⟨y,st hy,fix hy⟩
  have vac := vacuum_interior v.coreVac v.dom.oi (subset_closure.trans v.dom.first)
  have bound := hx v reg chart im eq
  refine ⟨ia.trans (interior_subset.trans (subset_union_left.trans inc)),vac,?_,?_⟩
  · exact hb v.F (vac.mono isOpen_interior (interior_subset.trans (subset_union_right.trans inc)))
      fun y m => (lt_min_iff.mp (bound y (.inr m) (inc (.inr m)))).2
  · exact ha v.F (vac.mono isOpen_interior (interior_subset.trans (subset_union_left.trans inc)))
      fun y m => (lt_min_iff.mp (bound y (.inl m) (inc (.inl m)))).1

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
