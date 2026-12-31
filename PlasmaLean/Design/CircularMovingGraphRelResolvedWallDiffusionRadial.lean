/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticMoment

/-! # Regularizing the inverse-cube angular corrector at zero momentum -/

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

/-- The profile factors into two smooth terms for positive regularization.
The second one will be used with the physical rest energy. -/
def radial (m : ℝ) (p : Space) := ‖p‖^2 / H m p

theorem floor_energy (h : 0 < m) (p : Space) : m ≤ H m p := by
  rw [Rel.Collision.H,Real.le_sqrt h.le (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radial_smooth (h : 0 < m) : ContDiff ℝ ∞ (radial m) :=
  (contDiff_id.norm_sq ℝ).div (Capped.shell_smooth h) (fun p => (H_pos h p).ne')

theorem radial_bounds (h : 0 < m) (p : Space) : radial m p ∈ Icc 0 ‖p‖ := by
  have a := H_pos h p
  refine ⟨div_nonneg (sq_nonneg _) a.le,(div_le_iff₀ a).mpr ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left (timelike h p).le (norm_nonneg _)

theorem radial_eq (h : 0 < m) (p : Space) :
    radial m p = H m p - m^2/H m p := by
  unfold radial
  have i := H_pos h p
  field_simp
  linarith only [H_sq m p]

theorem radial_deriv (h : 0 < m) (p : Space) : ‖fderiv ℝ (radial m) p‖ ≤ 2 := by
  apply norm_fderiv_le_of_lip' ℝ (by norm_num)
  filter_upwards with q
  have i := H_pos h p
  have j := H_pos h q
  have l : m^2 ≤ H m p*H m q := by
    rw [sq]
    exact mul_le_mul (floor_energy h _) (floor_energy h _) h.le i.le
  have t : 1+m^2/(H m p*H m q) ≤ 2 := by linarith [(div_le_one (mul_pos i j)).mpr l]
  have b : radial m q-radial m p =
      (1+m^2/(H m p*H m q))*(H m q-H m p) := by
    rw [radial_eq h,radial_eq h]
    field_simp
    ring
  rw [b,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+m^2/(H m p*H m q))]
  exact mul_le_mul t (H_lipschitz h q p) (abs_nonneg _) (by norm_num)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
