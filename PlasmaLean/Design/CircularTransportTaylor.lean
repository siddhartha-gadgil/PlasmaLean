/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs
public import Mathlib.Analysis.Complex.Liouville


/-! # Quadratic remainder from a bounded holomorphic update -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric MeasureTheory Filter Set Topology

theorem disc_remainder {g : ℂ → ℂ} {δ B : ℝ} (pd : 0 < δ) (small : δ ≤ 1/2)
    (hol : DifferentiableOn ℂ g (ball 0 (1/δ)))
    (bd : ∀ z ∈ ball (0:ℂ) (1/δ), ‖g z‖ ≤ B) :
    ‖g 1 - g 0 - deriv g 0‖ ≤ 16*B*δ^2 := by
  let r := (1/δ) * (2/5)
  have hp : 0 < r := by unfold r; positivity
  have room : 1 + r < 1/δ := by
    have h : 2 ≤ 1/δ := (le_div_iff₀ pd).mpr (by linarith)
    unfold r
    linarith
  have inc (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) : closedBall x r ⊆ ball 0 (1/δ) := by
    intro y hy
    rw [mem_closedBall] at hx hy
    exact mem_ball.mpr (by linarith [dist_triangle y x 0])
  have sub (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) : x ∈ ball (0:ℂ) (1/δ) :=
    inc x hx (mem_closedBall_self hp.le)
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self (by norm_num)
  have h1 : (1:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have hb := (norm_nonneg _).trans (bd 0 (sub 0 h0))
  have d2 (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) :
      ‖deriv (deriv g) x‖ ≤ 16*B*δ^2 := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hp
      (hol.mono (closure_ball_subset_closedBall.trans (inc x hx))).diffContOnCl
      (fun z hz => bd z (inc x hx (sphere_subset_closedBall hz)))
    rw [iteratedDeriv_succ,iteratedDeriv_one] at h
    refine h.trans ?_
    norm_num [Nat.factorial,r]
    field_simp
    nlinarith
  have d1 (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) :
      ‖deriv g x - deriv g 0‖ ≤ 16*B*δ^2 := by
    have h := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hol.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (sub z hz)))
      d2 h0 hx
    exact h.trans (mul_le_of_le_one_right (by positivity) (by simpa using hx))
  let F := fun z => g z - z * deriv g 0
  have df (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) : HasDerivAt F (deriv g x - deriv g 0) x := by
    simpa using! ((hol.differentiableAt (isOpen_ball.mem_nhds (sub x hx))).hasDerivAt.sub
      ((hasDerivAt_id' x).mul_const (deriv g 0)))
  have h := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (df z hz).differentiableAt)
    (fun z hz => by rw [(df z hz).deriv]; exact d1 z hz) h0 h1
  simpa [F,sub_right_comm (g 1) (deriv g 0)] using h

end PlasmaLean.Circular.CoilControl.Newton
