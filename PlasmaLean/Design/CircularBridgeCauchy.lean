/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs
public import Mathlib.Analysis.Complex.Liouville

/-! # Uniform Cauchy bounds on a smaller disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Metric

theorem disc_deriv {R M : ℝ} (pr : 0 < R) (n : ℕ) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 R) →
      (∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ M) →
      ∀ z ∈ ball (0:ℂ) (R/2), ‖iteratedDeriv n f z‖ ≤ C := by
  refine ⟨n.factorial * M / (R/2)^n,?_⟩
  intro f df bd z hz
  have sub : closedBall z (R/2) ⊆ ball 0 R := by
    intro w hw
    exact mem_ball.mpr (by linarith [mem_ball.mp hz,mem_closedBall.mp hw,dist_triangle w z 0])
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos pr)
  · exact ⟨df.mono (ball_subset_closedBall.trans sub),
      df.continuousOn.mono (closure_ball_subset_closedBall.trans sub)⟩
  · exact fun w hw => bd w (sub (sphere_subset_closedBall hw))

end PlasmaLean.Circular.CoilControl
