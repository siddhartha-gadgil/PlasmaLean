/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridCommon

/-! # Exact physical lifetimes and light-cone bounds along an entire observed history -/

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

variable {x z v : State}

/-- No hidden displacement is possible when both indices agree. -/
theorem feasible_refl (t : ℝ) (x : State) : feasible t t x x := by
  simp [feasible,causal]

/-- Light-cone and phase-clock constraints persist through adjacent steps. -/
theorem feasible_trans (a : r ≤ s) (b : s ≤ t) (h : feasible r s x z)
    (j : feasible s t z v) : feasible r t x v := by
  refine ⟨⟨h.1.1.trans j.1.1,?_⟩,?_⟩
  · have e := norm_sub_le_norm_sub_add_norm_sub v.2.1 z.2.1 x.2.1
    exact e.trans ((add_le_add j.1.2 h.1.2).trans (le_of_eq (by ring)))
  rcases h.2 with rfl|h'
  · rcases j.2 with rfl|k
    · exact .inl rfl
    exact .inr ⟨⟨a.trans k.1.1,k.1.2⟩,⟨a.trans k.2.1,k.2.2⟩⟩
  rcases j.2 with rfl|k
  · exact .inr ⟨⟨h'.1.1,h'.1.2.trans b⟩,⟨h'.2.1,h'.2.2.trans b⟩⟩
  exact .inr ⟨⟨h'.1.1,h'.1.2.trans b⟩,⟨a.trans k.2.1,k.2.2⟩⟩

/-- Between two observations the clock is exactly the scheduled time
clipped to the lifetime bounded by the outer two clocks. -/
theorem clipped (h : feasible r s x z) (j : feasible s t z v) :
    z.1 = max x.1 (min s v.1) := by
  rcases le_total s z.1 with a|a
  · rcases eq_or_lt_of_le a with e|e
    · rw [e,min_eq_left j.1.1,max_eq_right h.1.1]
    have k : x = z := h.2.resolve_right fun m => e.not_ge m.2.2
    rw [k,max_eq_left ((min_le_left _ _).trans a)]
  rcases eq_or_lt_of_le a with e|e
  · rw [← e,min_eq_left j.1.1,max_eq_right h.1.1]
  have k : z = v := j.2.resolve_right fun m => e.not_ge m.1.1
  rw [← k,min_eq_right a,max_eq_right h.1.1]

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- All ordered pairs of observations satisfy the phase support rule. -/
theorem ordered_pairs :
    ∀ᵐ w ∂H, ∀ a b : ℕ, a ≤ b → feasible (τ a) (τ b) (w a) (w b) := by
  have m : Monotone τ := monotone_nat_of_le_succ fun n => (p.step n).ordered
  filter_upwards [p.adjacent] with w e
  intro a b h
  induction b, h using Nat.le_induction with
  | base => exact feasible_refl _ _
  | succ n h ih => exact feasible_trans (m h) (p.step n).ordered ih (e n)

/-- All observed clocks in every finite window are fixed by its first
and last observed times. -/
theorem lifetimes :
    ∀ᵐ w ∂H, ∀ a n b : ℕ, a ≤ n → n ≤ b →
      (w n).1 = max (w a).1 (min (τ n) (w b).1) := by
  filter_upwards [p.ordered_pairs] with w e
  exact fun a n b j k => clipped (e a n j) (e n b k)

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
