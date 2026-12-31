/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionRadial

/-! # Uniform value and derivative bounds on the regularized momentum multiplier -/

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

/-- Times momentum, this tends to |p|³ times velocity in light-speed units. -/
def profile (i : Fin 4) (r : ℝ) := radial r * radial (SI.rest i)

theorem profile_smooth (i : Fin 4) (h : 0 < r) : ContDiff ℝ ∞ (profile i r) :=
  (radial_smooth h).mul (radial_smooth (SI.rest_pos i))

theorem profile_bound (i : Fin 4) (h : 0 < r) (p : Space) :
    |profile i r p| ≤ ‖p‖^2 := by
  obtain ⟨a,b⟩ := radial_bounds h p
  obtain ⟨c,d⟩ := radial_bounds (SI.rest_pos i) p
  rw [profile,Pi.mul_apply,abs_of_nonneg (mul_nonneg a c),sq]
  exact mul_le_mul b d c (norm_nonneg _)

theorem profile_deriv (i : Fin 4) (h : 0 < r) (p : Space) :
    ‖fderiv ℝ (profile i r) p‖ ≤ 4*‖p‖ := by
  have j := SI.rest_pos i
  rw [profile,fderiv_mul ((radial_smooth h).differentiable (by simp) p)
    ((radial_smooth j).differentiable (by simp) p)]
  apply (norm_add_le ..).trans
  obtain ⟨a,b⟩ := radial_bounds h p
  obtain ⟨c,d⟩ := radial_bounds j p
  rw [norm_smul,norm_smul,Real.norm_of_nonneg a,Real.norm_of_nonneg c,
    show 4*‖p‖ = ‖p‖*2+‖p‖*2 by ring]
  exact add_le_add (mul_le_mul b (radial_deriv j p) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul d (radial_deriv h p) (norm_nonneg _) (norm_nonneg _))

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
