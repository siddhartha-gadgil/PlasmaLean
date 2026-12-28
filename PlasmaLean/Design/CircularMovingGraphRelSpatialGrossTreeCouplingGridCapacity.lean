/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFibres

/-! # From rational window budgets to bounds at arbitrary phase clocks -/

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
variable {M : Measure State} {ε : ℝ}

/-- Approximate a lower clock from below. At the left endpoint of the
pulse the open endpoint convention already applies. -/
theorem lower_stamp (v : r ∈ I) (e : 0 < ε) :
    ∃ a : Stamp, instant a ≤ r ∧ r - ε < instant a ∧
      ∀ x : ℝ, 0 < x → r ≤ x → instant a < x := by
  rcases eq_or_lt_of_le v.1 with j|j
  · refine ⟨first,?_,?_,?_⟩ <;> rw [instant_first] <;> subst r
    · exact le_rfl
    · exact sub_lt_self _ e
    · exact fun _ h _ => h
  obtain ⟨q,l,k⟩ := exists_rat_btwn (max_lt j (sub_lt_self r e))
  exact ⟨⟨q,⟨(le_max_left _ _).trans l.le,k.le.trans v.2⟩⟩,
    k.le,(le_max_right _ _).trans_lt l,fun _ _ h => k.trans_le h⟩

/-- Approximate an upper clock from above using a rational observation. -/
theorem upper_stamp (v : s ∈ I) (e : 0 < ε) :
    ∃ b : Stamp, s ≤ instant b ∧ instant b < s + ε := by
  rcases eq_or_lt_of_le v.2 with j|j
  · refine ⟨last,?_,?_⟩ <;> rw [instant_last,j]
    exact lt_add_of_pos_right _ e
  obtain ⟨q,l,k⟩ := exists_rat_btwn (lt_min j (lt_add_of_pos_right s e))
  exact ⟨⟨q,⟨v.1.trans l.le,(k.trans_le (min_le_left _ _)).le⟩⟩,l.le,
    k.trans_le (min_le_right _ _)⟩

/-- Arbitrary events whose clocks lie in a closed interval are bounded
by its duration. In particular the conditional time law has no atoms. -/
theorem Capacity.window (h : Capacity M) (v : r ∈ I) (w : s ∈ I) (l : r ≤ s)
    {U : Set State} (k : ∀ᵐ z ∂M, z ∈ U → 0 < z.1 ∧ z.1 ∈ Icc r s) :
    M U ≤ ENNReal.ofReal (s-r) := by
  have step (ε : ℝ) (e : 0 < ε) : M U ≤ ENNReal.ofReal (s-r+ε) := by
    obtain ⟨a,j,c,u⟩ := lower_stamp v (half_pos e)
    obtain ⟨b,t,d⟩ := upper_stamp w (half_pos e)
    have q : U ≤ᵐ[M] slot (instant a) (instant b) := by
      filter_upwards [k] with z g
      intro m
      exact ⟨u z.1 (g m).1 (g m).2.1,(g m).2.2.trans t⟩
    exact (measure_mono_ae q).trans ((h a b (instant_le.mp (j.trans (l.trans t)))).trans
      (ENNReal.ofReal_le_ofReal (by linarith only [c,d])))
  have f : M U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (step 1 one_pos)
  rw [← ENNReal.ofReal_toReal f]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro ε e
  have j := ENNReal.toReal_mono ENNReal.ofReal_ne_top (step ε e)
  rwa [ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr l) e.le)] at j

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
