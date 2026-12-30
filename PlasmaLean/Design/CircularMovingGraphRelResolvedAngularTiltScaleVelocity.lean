/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionFrames
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaledData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapEquality

/-! # Mass-dependent speed estimates uniform at the momentum cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

theorem ray_norm (w : Ray) : ‖(w:Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property

theorem m_le (m : ℝ) (p : Space) : m ≤ H m p := by
  rw [H]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem speed_size (pm : 0 < m) (p : Space) : ‖V m p‖ ≤ ‖p‖ * m⁻¹ := by
  rw [Average.V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (H_pos pm p)),mul_comm]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ pm (m_le _ _))
    (norm_nonneg _)

theorem speed_ne (pm : 0 < m) (z : p ≠ 0) : V m p ≠ 0 :=
  smul_ne_zero (inv_pos.mpr (H_pos pm p)).ne' z

theorem recover (pm : 0 < m) (p : Space) : H m p • V m p = p := by
  rw [V,smul_inv_smul₀ (H_pos pm p).ne']

theorem distance (pm : 0 < m) (p q : Space) : ‖V m p - V m q‖ ≤ (2/m) * ‖p-q‖ := by
  have a : H m p • (V m p - V m q) = (p-q) - (H m p-H m q) • V m q := by
    rw [smul_sub,sub_smul,recover pm,recover pm]
    abel
  have b := norm_sub_le (p-q) ((H m p-H m q) • V m q)
  rw [← a,norm_smul,Real.norm_eq_abs,abs_of_pos (H_pos pm _),norm_smul,Real.norm_eq_abs] at b
  have c := mul_le_mul (H_lipschitz pm p q) (Average.V_bound pm q) (norm_nonneg _) (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ pm]
  have h := mul_le_mul_of_nonneg_right (m_le m p) (norm_nonneg (V m p - V m q))
  linarith only [b,c,h]

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
