/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEvents

/-! # No marks outside the lifetime of the recorded history -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- A mark in a time window can only be attached to a history whose
phase clock at the left endpoint lies in the closed window. Otherwise
the event is known and the clock is constant by the causal constraint. -/
theorem marked_start (h : a ≤ b) :
    ∀ᵐ z ∂Q, z.2.1 ∈ Ioc (instant a) (instant b) →
      (z.1 a).1 ∈ Icc (instant a) (instant b) := by
  let V := {z : Book | (z a).1 ∉ Icc (instant a) (instant b)}
  have m : MeasurableSet V :=
    ((measurable_fst.comp (measurable_pi_apply _)) measurableSet_Icc).compl
  have k (z : Book) : through a z ∈ V ↔ z ∈ V := by simp [V,through]
  have e := p.elapsed_event h m k
  have d : (fun z : Book => (z b).1) =ᵐ[P.restrict V] fun z => (z a).1 := by
    filter_upwards [ae_restrict_mem m,ae_restrict_of_ae p.ordered] with z r q
    exact congrArg Prod.fst (((q _ _ h).2.resolve_right fun l => r l.1).symm)
  have := p.marked
  rw [integral_congr_ae d,sub_self,measureReal_eq_zero_iff] at e
  rw [ae_iff]
  apply measure_mono_null _ e
  intro z r
  have q := not_imp.mp r
  exact ⟨q.2,q.1⟩

/-- At every rational observation before the mark, the death clock is
at least that observation. -/
theorem before_mark (a : Stamp) : ∀ᵐ z ∂Q, instant a < z.2.1 → instant a ≤ (z.1 last).1 := by
  filter_upwards [p.time,p.marked_start (le_last a),p.lift p.ordered] with z t h k
  intro r
  rw [instant_last] at h
  exact (h ⟨r,t.2⟩).1.trans (k a last (le_last a)).1.1

/-- Each observation after the mark must follow the birth clock. -/
theorem after_mark (a : Stamp) : ∀ᵐ z ∂Q, z.2.1 < instant a → (z.1 first).1 ≤ instant a := by
  filter_upwards [p.time,p.marked_start (first_le a)] with z t h
  intro r
  rw [instant_first] at h
  exact (h ⟨t.1,r.le⟩).2

/-- The actual birth and removal clocks bound the mark on almost
every joint observation, independently of the occupation disintegration. -/
theorem within_lifetime : ∀ᵐ z ∂Q, z.2.1 ∈ Icc (z.1 first).1 (z.1 last).1 := by
  filter_upwards [p.time,p.marked_support,ae_all_iff.mpr p.before_mark,
    ae_all_iff.mpr p.after_mark] with z t k h j
  constructor
  · by_contra! e
    obtain ⟨q,u,v⟩ := exists_rat_btwn e
    have b : (z.1 first).1 ≤ 10 := (k.1 first (mem_univ _)).1.2
    exact v.not_ge (j ⟨q,⟨t.1.le.trans u.le,v.le.trans b⟩⟩ u)
  by_contra! e
  obtain ⟨q,u,v⟩ := exists_rat_btwn e
  have b : 0 ≤ (z.1 last).1 := (k.1 last (mem_univ _)).1.1
  exact u.not_ge (h ⟨q,⟨b.trans u.le,v.le.trans t.2⟩⟩ v)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
