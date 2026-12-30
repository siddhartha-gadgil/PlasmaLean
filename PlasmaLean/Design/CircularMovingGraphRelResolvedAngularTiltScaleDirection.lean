/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleVelocity

/-! # Scalar angular coordinates and streaming multiplier -/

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

def z (p w : Space) := -⟪p,w⟫ / ‖p‖
def ν (α : ℝ) (p : Space) := α / ‖p‖^3

theorem speed_norm (pm : 0 < m) (p : Space) : ‖V m p‖ = (H m p)⁻¹ * ‖p‖ := by
  rw [V,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (H_pos pm p))]

theorem speed_same (pm : 0 < m) {q : Space} (h : ‖q‖ = ‖p‖) : ‖V m q‖ = ‖V m p‖ := by
  rw [speed_norm pm,speed_norm pm,H,H,h]

theorem speed_identity (pm : 0 < m) (nz : p ≠ 0) (w : Space) :
    1 + ⟪V m p,w⟫ = 1 - ‖V m p‖*z p w := by
  have t := norm_pos_iff.mpr nz
  rw [speed_norm pm,z,V,real_inner_smul_left]
  field_simp
  ring

theorem direction (w : Ray) (nz : p ≠ 0) : z p w ∈ Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  rw [z,abs_div,abs_neg,abs_norm,div_le_iff₀ (norm_pos_iff.mpr nz),one_mul]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [ray_norm,mul_one])

theorem nonnegative (a : 0 ≤ α) (p : Space) : 0 ≤ ν α p := by
  unfold ν
  positivity

theorem velocity_lipschitz (pm : 0 < m) :
    LipschitzWith ⟨2/m,by positivity⟩ (V m) :=
  lipschitzWith_iff_norm_sub_le.mpr (distance pm)

theorem dV (pm : 0 < m) (p : Space) : ‖fderiv ℝ (V m) p‖ ≤ 2/m :=
  norm_fderiv_le_of_lipschitz ℝ (velocity_lipschitz pm)

theorem dv (pm : 0 < m) (p : Space) : ‖fderiv ℝ (fun q => ‖V m q‖) p‖ ≤ 2/m :=
  norm_fderiv_le_of_lipschitz ℝ (velocity_lipschitz pm).norm

theorem dr (p : Space) : ‖fderiv ℝ (fun x : Space => ‖x‖) p‖ ≤ 1 :=
  by simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀:=p) (lipschitzWith_one_norm (E:=Space)))

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
