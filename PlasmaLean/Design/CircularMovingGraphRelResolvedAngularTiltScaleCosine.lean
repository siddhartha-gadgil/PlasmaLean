/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleInner

/-! # First derivatives of the negative direction cosine -/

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

theorem Cap.neg {g : Space → ℝ} {A B : ℝ} (c : Cap g p A B) :
    Cap (fun q => -g q) p A B := by
  refine ⟨c.diff.neg,by simpa using c.val,?_⟩
  rw [fderiv_fun_neg,norm_neg]
  exact c.slope

theorem z_w (w : Ray) (nz : p ≠ 0) :
    Cap (fun u => z p u) (w:Space) 1 1 := by
  have hp := norm_pos_iff.mpr nz
  have ci : Cap (fun u => ⟪p,u⟫) (w:Space) ‖p‖ ‖p‖ := by
    simpa [ray_norm,fderiv_id,ContinuousLinearMap.norm_id] using inner_cap (p:=(w:Space)) differentiableAt_id p
  have c := ci.neg.mul (Cap.const (w:Space) (le_of_eq (abs_of_pos (inv_pos.mpr hp))))
  simpa [z,div_eq_mul_inv,hp.ne'] using c

theorem z_p (w : Ray) (nz : p ≠ 0) :
    Cap (fun q => z q w) p 1 (2 / ‖p‖) := by
  have hp := norm_pos_iff.mpr nz
  have ci : Cap (fun q => ⟪q,(w:Space)⟫) p ‖p‖ 1 := by
    simpa [ray_norm,fderiv_id,ContinuousLinearMap.norm_id] using inner_swap (p:=p) differentiableAt_id (w:Space)
  have h := radial nz (hasDerivAt_inv hp.ne') le_rfl
  rw [abs_neg,abs_of_pos (inv_pos.mpr (pow_pos hp 2)),abs_of_pos (inv_pos.mpr hp)] at h
  simp only [z,div_eq_mul_inv]
  refine (ci.neg.mul h).weaken ?_ ?_
  · rw [mul_inv_cancel₀ hp.ne']
  field_simp
  linarith

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
