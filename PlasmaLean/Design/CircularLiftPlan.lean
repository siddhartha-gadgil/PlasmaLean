/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftLabels
public import PlasmaLean.Design.CircularLiftSchedule
public import PlasmaLean.Design.CircularLiftZero

/-! # Uniform margins for the analytic iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

structure Plan where
  s : ℝ
  σ : ℝ
  e : ℝ
  A : ℝ
  D : ℝ
  r : ℝ
  ρ : ℝ
  L : ℝ
  B : ℝ
  m : ℝ
  M : ℝ
  γ : ℝ
  hp : 0 < γ
  hg : γ ≤ 1
  hm : 0 < m
  hM : 0 ≤ M
  hL : 0 ≤ L
  hr : 0 < r
  cap : r ≤ 1/2
  disc : 0 < ρ
  run : Schedule s σ e A D r

namespace Plan
variable (q : Plan)

def scale {ω : ℝ} (hw : ω ∈ retained q.γ 3) (n : ℕ) : Scale :=
  ⟨ω,q.γ,q.run.width n,q.run.loss n,q.run.budget.e n,q.M,q.m,
   q.hp,q.hg,hw,q.run.pos n,q.run.unit n,q.run.room n,q.run.budget.hn n,q.hM,q.hm⟩

def spent (n : ℕ) := ∑ k ∈ Finset.range n, q.run.budget.cost k

theorem cost_nn (n : ℕ) : 0 ≤ q.run.budget.cost n :=
  mul_nonneg q.run.budget.hd (mul_nonneg
    (pow_nonneg (zero_le_one.trans q.run.budget.hb) _) (q.run.budget.hn n))

theorem spent_succ (n : ℕ) : q.spent (n+1) = q.spent n + q.run.budget.cost n :=
  Finset.sum_range_succ _ n

theorem spent_le (n : ℕ) : q.spent n ≤ q.r/2 :=
  (q.run.budget.summable.sum_le_tsum _ (fun i _ => q.cost_nn i)).trans q.run.total

theorem cost_le (n : ℕ) : q.run.budget.cost n ≤ q.r/2 := by
  have a := q.spent_le (n+1)
  rw [q.spent_succ] at a
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => q.cost_nn i))).trans a

theorem width_le (n : ℕ) : q.run.width n ≤ q.s := by
  induction n with
  | zero => exact q.run.init.le
  | succ n ih => rw [q.run.shrink]; linarith [q.run.pos n]

end Plan

structure Allowed (q : Plan) (ω : ℝ) : Prop where
  hw : ω ∈ retained q.γ 3
  rate : 2*loss (q.scale hw 0) q.L q.r q.B ≤ q.A
  cost : 2*amp (q.scale hw 0) q.L * (q.scale hw 0).K ≤ q.D

end PlasmaLean.Circular.CoilControl.Newton
