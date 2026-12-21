/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareData


/-! # Small-pressure estimate on a half-radius disc -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

theorem small_disc {ρ B : ℝ} {f : ℂ → ℂ} (pr : 0 < ρ)
    (hol : DifferentiableOn ℂ f (ball 0 ρ))
    (bd : ∀ t ∈ ball (0:ℂ) ρ, ‖f t‖ ≤ B) {z : ℂ} (hz : ‖z‖ < ρ/2) :
    ‖f z - f 0‖ ≤ (2*B/ρ)*‖z‖ := by
  have d (x : ℂ) (hx : x ∈ ball (0:ℂ) (ρ/2)) : ‖deriv f x‖ ≤ 2*B/ρ := by
    have sub : closedBall x (ρ/2) ⊆ ball (0:ℂ) ρ := by
      intro w hw
      exact mem_ball.mpr (by linarith [mem_ball.mp hx,mem_closedBall.mp hw,dist_triangle w x 0])
    rw [show 2*B/ρ = B/(ρ/2) by ring]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pr)
      (hol.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl
      (fun w hw => bd w (sub (sphere_subset_closedBall hw)))
  have sub : ball (0:ℂ) (ρ/2) ⊆ ball 0 ρ := ball_subset_ball (half_le_self pr.le)
  simpa using (convex_ball (0:ℂ) (ρ/2)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => hol.differentiableAt (isOpen_ball.mem_nhds (sub hx)))
    d (mem_ball_self (half_pos pr)) (mem_ball_zero_iff.mpr hz)

end PlasmaLean.Circular.CoilControl.Newton
