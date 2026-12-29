/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductTransfer

/-! # An adapted left-endpoint test for the live time interval -/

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
variable {G : ℕ → State → ℝ} {g₀ : State → ℝ}

theorem preceding_strict (n : ℕ) (h : t ∈ Ioc (0:ℝ) 10) :
    instant (preceding n t) < t := by
  have k : ⌈t * (n+1)⌉₊ ≤ 10*(n+1) := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right h.2 (by positivity)
  have u : 0 < t * (n+1) := mul_pos h.1 (by positivity)
  have m := Nat.ceil_pos.mpr u
  rw [preceding,tick_time ((Nat.sub_le _ _).trans k),div_lt_iff₀ (by positivity),
    Nat.cast_sub (show 1 ≤ ⌈t * (n+1)⌉₊ from m),Nat.cast_one,sub_lt_iff_lt_add]
  exact Nat.ceil_lt_add_one u.le

theorem left_time (a : t ∈ I) :
    Tendsto (fun n => (leftEnd n t).val) atTop (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => preceding_gap _ a) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem left_activity (h : ∀ s ∈ I, (travel z s).1 =
    max (z first).1 (min s (z last).1)) (a : t ∈ Ioc (0:ℝ) 10) :
    ∀ᶠ n in atTop, (travel z (leftEnd n t).val).1 = (leftEnd n t).val ↔ t ∈ lived z := by
  have l := left_time (show t ∈ I from ⟨a.1.le,a.2⟩)
  by_cases b : t ≤ (z first).1
  · refine Eventually.of_forall fun n => iff_of_false ?_ (fun c => b.not_gt c.1)
    rw [h _ (leftEnd n t).property]
    exact ne_of_gt (lt_of_lt_of_le ((preceding_strict n a).trans_le b) (le_max_left ..))
  have e := lt_of_not_ge b
  by_cases c : t ≤ (z last).1
  · filter_upwards [l.eventually (lt_mem_nhds e)] with n q
    have k : (leftEnd n t).val ≤ (z last).1 := (preceding_strict n a).le.trans c
    rw [h _ (leftEnd n t).property,min_eq_left k,max_eq_right q.le]
    exact iff_of_true rfl ⟨e,c⟩
  filter_upwards [l.eventually (lt_mem_nhds e),l.eventually (lt_mem_nhds (lt_of_not_ge c))]
    with n u q
  rw [h _ (leftEnd n t).property]
  exact iff_of_false (ne_of_lt (max_lt u ((min_le_right ..).trans_lt q))) (fun e => c e.2)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
