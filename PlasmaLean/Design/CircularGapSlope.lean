/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapRoot
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Normalizing the period remainder on a set of admissible windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Filter Topology

theorem period_lip {s : Set (ℝ × ℝ)} {b e : ℝ × ℝ → ℝ} {b₁ A δ C t : ℝ}
    (ha : 0 < A) (hl : 0 < δ) (small : 2*A*C*(t+δ^2) ≤ δ)
    (form : ∀ p ∈ s, b p = b₁ + (p.2 - p.1)/A + e p)
    (control : ∀ p ∈ s, ∀ q ∈ s, δ * |e p - e q| ≤ C*(t+δ^2)*dist p q) :
    LipschitzOnWith (1/2) (fun p : ℝ × ℝ => A*b p - (p.2 - p.1)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have h (x) (hx : x ∈ s) : A*b x - (x.2 - x.1) = A*b₁ + A*e x := by
    rw [form x hx]
    field_simp
    ring
  change dist (A*b p - (p.2 - p.1)) (A*b q - (q.2 - q.1)) ≤ _
  rw [h p hp,h q hq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha]
  norm_num
  apply le_of_mul_le_mul_left _ hl
  linarith [mul_le_mul_of_nonneg_left (control p hp q hq) ha.le,
    mul_le_mul_of_nonneg_right small (dist_nonneg (x := p) (y := q))]

theorem period_small (M C : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ A : ℝ, 0 < A → A ≤ M →
      2*A*C*(u^3+(u^2)^2) ≤ u^2 := by
  have h : Continuous (fun u : ℝ => 2*M*|C| * (u+u^2)) :=
    continuous_const.mul (continuous_id.add (continuous_id.pow 2))
  have ev : ∀ᶠ u : ℝ in 𝓝 0, 2*M*|C| * (u+u^2) < 1 :=
    h.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu pos
  intro A ha hm
  have nc : A*C ≤ M*|C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self C) ha.le).trans
      (mul_le_mul_of_nonneg_right hm (abs_nonneg C))
  have np : 0 ≤ u+u^2 := add_nonneg (show 0 < u from pos).le (sq_nonneg _)
  have ub : 2*A*C*(u+u^2) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right nc np]
  linarith [mul_le_mul_of_nonneg_right ub (sq_nonneg u)]

end PlasmaLean.Circular.CoilControl
