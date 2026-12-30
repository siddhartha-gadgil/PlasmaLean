/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleCap

/-! # Scale-sensitive estimates on collision rate and cutoff -/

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

theorem radial {u : ℝ → ℝ} {d B : ℝ} (nz : p ≠ 0) (h : HasDerivAt u d ‖p‖)
    (k : |d| ≤ B) :
    Cap (fun q => u ‖q‖) p |u ‖p‖| B := by
  have e : DifferentiableAt ℝ (fun q : Space => ‖q‖) p := differentiableAt_id.norm ℝ nz
  have j := h.comp_hasFDerivAt (f:=fun q : Space => ‖q‖) p e.hasFDerivAt
  refine ⟨j.differentiableAt,le_rfl,?_⟩
  change ‖fderiv ℝ (u ∘ fun q : Space => ‖q‖) p‖ ≤ B
  rw [j.fderiv,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (dr p)).trans k

theorem cutoff (cut : Cut χ ρ D) (nz : p ≠ 0) :
    Cap (fun q => χ ‖q‖) p 1 (D / ‖p‖) := by
  have hp := norm_pos_iff.mpr nz
  refine (radial nz ((cut.smooth.differentiable (by simp) ‖p‖).hasDerivAt)
    (B:=D/‖p‖) ?_).weaken ?_ le_rfl
  · rw [le_div_iff₀ hp,mul_comm]
    exact cut.slope _ hp
  rw [abs_of_nonneg (cut.range _).1]
  exact (cut.range _).2

theorem rate (pα : 0 ≤ α) (nz : p ≠ 0) :
    Cap (ν α) p (ν α p) (3 * ν α p / ‖p‖) := by
  have hp := norm_pos_iff.mpr nz
  have a := nonnegative pα p
  have e : HasDerivAt (fun y => α / y^3) (-(3 * ν α p / ‖p‖)) ‖p‖ := by
    convert (hasDerivAt_const ‖p‖ α).div ((hasDerivAt_id' ‖p‖).pow 3)
      (pow_ne_zero 3 hp.ne') using 1
    simp [ν]
    field_simp
  refine (radial nz e (B:=3 * ν α p / ‖p‖) ?_).weaken (le_of_eq (abs_of_nonneg a)) le_rfl
  rw [abs_neg,abs_of_nonneg (by positivity)]

theorem clock (pα : 0 ≤ α) (pξ : 0 ≤ ξ) (nz : p ≠ 0) :
    Cap (fun q => ν α q * ξ) p (ν α p * ξ) (3 * ν α p / ‖p‖ * ξ) := by
  simpa [mul_comm] using (rate pα nz).mul (Cap.const p (le_of_eq (abs_of_nonneg pξ)))

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
