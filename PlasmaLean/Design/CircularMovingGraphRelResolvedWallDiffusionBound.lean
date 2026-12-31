/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionDrift

/-! # Streaming and Lorentz errors for the angular corrector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

theorem error_bound (i : Fin 4) (hr : 0 < r) (s : ContDiff ℝ ∞ χ)
    (x p v : Space) :
    |error i r χ x p v| ≤
      ‖p‖ ^ 3 * SI.light * ‖fderiv ℝ (fderiv ℝ χ) x‖ +
        5 * ‖p‖ ^ 2 * ‖fderiv ℝ χ x‖ * ‖v‖ := by
  have u (w : Space) : |⟪w, direction χ x⟫| ≤ ‖w‖ * ‖fderiv ℝ χ x‖ := by
    rw [← direction_norm]
    exact abs_real_inner_le_norm _ _
  have t : |fderiv ℝ (profile i r) p v| ≤ 4 * ‖p‖ * ‖v‖ :=
    ((fderiv ℝ (profile i r) p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (profile_deriv i hr p) (norm_nonneg _))
  have w := profile_bound i hr p
  unfold error
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
  · rw [abs_mul]
    refine (mul_le_mul w (abs_real_inner_le_norm _ _) (abs_nonneg _) (sq_nonneg _)).trans ?_
    have h := (direction_deriv s x (SI.speed i p)).trans
      (mul_le_mul_of_nonneg_left (SI.speed_le i p) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (norm_nonneg p)) (sq_nonneg _)).trans_eq ?_
    ring
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul w (u v) (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul (u p) t (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem drift_bound (y : SI.System W) (i : Fin 4) (s : ContDiff ℝ ∞ χ)
    (ha : 0 < α) (hr : 0 < r) (hp : 0 < P) (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P)
    (nu : y.ν i ‖z.2.2‖ = α / ‖z.2.2‖ ^ 3) :
    |(corrected y i χ α r P).2.1 z| ≤
      r * (SI.light / SI.rest i) * ‖fderiv ℝ χ z.2.1‖ +
      gain α * (‖z.2.2‖ ^ 3 * SI.light * ‖fderiv ℝ (fderiv ℝ χ) z.2.1‖ +
        5 * ‖z.2.2‖ ^ 2 * ‖fderiv ℝ χ z.2.1‖ * ‖lorentz y i z‖) := by
  rw [drift_eq y i χ α r hp z h nu]
  refine (abs_add_le _ _).trans (add_le_add (cancellation i hr ha χ _ _) ?_)
  rw [abs_mul, abs_of_pos (gain_pos ha)]
  exact mul_le_mul_of_nonneg_left (error_bound i hr s _ _ _) (gain_pos ha).le

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
