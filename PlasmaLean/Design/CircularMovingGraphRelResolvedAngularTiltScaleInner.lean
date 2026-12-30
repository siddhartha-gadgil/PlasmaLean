/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleRadial

/-! # Differentiation with one fixed factor in a transverse product -/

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

theorem inner_cap {G : Space → Space} (g : DifferentiableAt ℝ G p) (b : Space) :
    Cap (fun q => ⟪b,G q⟫) p (‖b‖ * ‖G p‖) (‖b‖ * ‖fderiv ℝ G p‖) := by
  have j : DifferentiableAt ℝ (fun _ : Space => b) p := differentiableAt_const _
  refine ⟨j.inner ℝ g,abs_real_inner_le_norm _ _,?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [fderiv_inner_apply ℝ j g v]
  simp only [fderiv_const_apply]
  change ‖⟪b,fderiv ℝ G p v⟫ + ⟪(0:Space),G p⟫‖ ≤ _
  rw [inner_zero_left,add_zero]
  rw [mul_assoc,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ G p).le_opNorm _) (norm_nonneg _))

theorem inner_swap {G : Space → Space} (g : DifferentiableAt ℝ G p) (b : Space) :
    Cap (fun q => ⟪G q,b⟫) p (‖G p‖ * ‖b‖) (‖fderiv ℝ G p‖ * ‖b‖) := by
  rw [show (fun q => ⟪G q,b⟫) = (fun q => ⟪b,G q⟫) from funext fun _ => real_inner_comm _ _,
    mul_comm _ ‖b‖,mul_comm _ ‖b‖]
  exact inner_cap g b

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
