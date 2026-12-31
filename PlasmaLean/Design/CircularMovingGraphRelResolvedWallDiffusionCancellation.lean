/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionJet

/-! # The singular collision term cancels transport up to a uniform error -/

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

theorem gain_pos (h : 0 < α) : 0 < gain α :=
  div_pos light_pos (mul_pos two_pos h)

theorem profile_identity (i : Fin 4) (hr : 0 < r) (ha : 0 < α) (p : Space) :
    gain α * profile i r p * (2 * (α / ‖p‖ ^ 3)) =
      ‖p‖ / Rel.Collision.H r p * (SI.light * (Rel.Collision.H (SI.rest i) p)⁻¹) := by
  by_cases h : ‖p‖ = 0
  · simp [h]
  have h₁ := H_pos hr p
  have h₂ := H_pos (SI.rest_pos i) p
  rw [gain, profile, Pi.mul_apply, radial, radial]
  field_simp

theorem residual (hr : 0 < r) (p : Space) :
    0 ≤ 1 - ‖p‖ / Rel.Collision.H r p ∧
    (1 - ‖p‖ / Rel.Collision.H r p) * ‖p‖ ≤ r := by
  have k := H_pos hr p
  have q := timelike hr p
  refine ⟨sub_nonneg.mpr ((div_le_one k).mpr q.le), ?_⟩
  have h : Rel.Collision.H r p ≤ ‖p‖ + r := by
    nlinarith only [H_sq r p, k, hr, norm_nonneg p, mul_nonneg hr.le (norm_nonneg p)]
  calc
    _ ≤ (1 - ‖p‖ / Rel.Collision.H r p) * Rel.Collision.H r p :=
      mul_le_mul_of_nonneg_left q.le (sub_nonneg.mpr ((div_le_one k).mpr q.le))
    _ ≤ r := by rw [sub_mul, one_mul, div_mul_cancel₀ _ k.ne']; linarith only [h]

/-- This estimate includes zero momentum, where the collision frequency
in the weak equation is defined by total division. -/
theorem cancellation (i : Fin 4) (hr : 0 < r) (ha : 0 < α)
    (χ : Space → ℝ) (x p : Space) :
    |fderiv ℝ χ x (SI.speed i p) - gain α * profile i r p *
      (2 * (α / ‖p‖ ^ 3)) * ⟪p, direction χ x⟫| ≤
      r * (SI.light / SI.rest i) * ‖fderiv ℝ χ x‖ := by
  let u := ‖p‖ / Rel.Collision.H r p
  let b := SI.light * (Rel.Collision.H (SI.rest i) p)⁻¹
  have sp : SI.speed i p = b • p := (smul_smul SI.light _ p)
  have bpos : 0 < b := mul_pos light_pos (inv_pos.mpr (H_pos (SI.rest_pos i) p))
  have small : b ≤ SI.light / SI.rest i := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (H_pos (SI.rest_pos i) p) (SI.rest_pos i)).mpr
        (floor_energy (SI.rest_pos i) p)) light_pos.le
  have a := residual hr p
  rw [profile_identity i hr ha, sp, map_smul, smul_eq_mul, direction_value]
  change |b * _ - u * b * _| ≤ _
  rw [show b * (fderiv ℝ χ x) p - u * b * (fderiv ℝ χ x) p =
    (1 - u) * b * (fderiv ℝ χ x) p by ring, abs_mul,
    abs_of_nonneg (mul_nonneg a.1 bpos.le)]
  have l : |fderiv ℝ χ x p| ≤ ‖fderiv ℝ χ x‖ * ‖p‖ := (fderiv ℝ χ x).le_opNorm p
  refine (mul_le_mul_of_nonneg_left l (mul_nonneg a.1 bpos.le)).trans ?_
  rw [show (1 - u) * b * (‖fderiv ℝ χ x‖ * ‖p‖) =
      ((1 - u) * ‖p‖) * b * ‖fderiv ℝ χ x‖ by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul a.2 small bpos.le hr.le) (norm_nonneg _)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
