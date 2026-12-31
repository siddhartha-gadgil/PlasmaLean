/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionProfile

/-! # A radial localization independent of the phase chamber -/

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

/-- A bump on squared radius. This way rotational invariance is exact even if
the ambient bump chosen by typeclass search is anisotropic. -/
def clip : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

def window (P : ℝ) (p : Space) : ℝ := clip (‖p‖ ^ 2 / P ^ 2)

def weight (i : Fin 4) (r P : ℝ) := window P * profile i r

theorem weight_smooth (i : Fin 4) (h : 0 < r) (P : ℝ) :
    ContDiff ℝ ∞ (weight i r P) := by
  have s : ContDiff ℝ ∞ (window P) :=
    clip.contDiff.comp ((contDiff_id.norm_sq ℝ).div_const _)
  exact s.mul (profile_smooth i h)

theorem weight_invariant (i : Fin 4) (r P : ℝ) (p q : Space) (h : ‖p‖ ^ 2 = ‖q‖ ^ 2) :
    weight i r P p = weight i r P q := by
  simp [weight, window, profile, radial, Rel.Collision.H, h]

theorem weight_inside (i : Fin 4) (r : ℝ) (hp : 0 < P) (h : ‖p‖ ≤ P) :
    weight i r P =ᶠ[𝓝 p] profile i r := by
  have u : ‖p‖ ^ 2 / P ^ 2 ∈ ball (0 : ℝ) clip.rIn := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt ((div_le_one (by positivity : 0 < P ^ 2)).mpr
      (pow_le_pow_left₀ (norm_nonneg p) h 2)) (show (1 : ℝ) < 2 by norm_num)
  have c : Continuous (fun q : Space => ‖q‖ ^ 2 / P ^ 2) := by fun_prop
  filter_upwards [c.continuousAt.eventually (clip.eventuallyEq_one_of_mem_ball u)]
    with q eq
  exact (congrArg (· * profile i r q) eq).trans (one_mul _)

theorem weight_bound (i : Fin 4) (hr : 0 < r) (hp : 0 < P) (p : Space) :
    |weight i r P p| * ‖p‖ ≤ (2 * P) ^ 3 := by
  by_cases b : ‖p‖ ≤ 2 * P
  · rw [weight, Pi.mul_apply, abs_mul, window, abs_of_nonneg clip.nonneg]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) clip.le_one).trans (profile_bound i hr p))
      (norm_nonneg p)) ?_
    rw [← pow_succ]
    exact pow_le_pow_left₀ (norm_nonneg p) b 3
  have a : (4 : ℝ) ≤ dist (‖p‖ ^ 2 / P ^ 2) 0 := by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    simpa [mul_pow,show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) (le_of_not_ge b) 2
  rw [weight, Pi.mul_apply, window, clip.zero_of_le_dist a, zero_mul, abs_zero, zero_mul]
  positivity

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
