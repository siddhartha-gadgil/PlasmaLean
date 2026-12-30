/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleCosine

/-! # The transverse factor on the unit sphere -/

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

structure RayBound (ℓ : Space → Space) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  value : ∀ w : Ray, ‖ℓ w‖ ≤ B
  slope : ∀ w : Ray, ‖fderiv ℝ ℓ (w:Space)‖ ≤ B

theorem ray_bound (tr : Transverse m ℓ a) : ∃ B, RayBound ℓ B := by
  have c := isCompact_sphere (0:Space) 1
  obtain ⟨A,h⟩ := c.exists_bound_of_continuousOn tr.smooth.continuous.continuousOn
  obtain ⟨B,k⟩ := c.exists_bound_of_continuousOn
    (tr.smooth.continuous_fderiv (by simp)).continuousOn
  exact ⟨max 0 (max A B),le_max_left _ _,
    fun w => (h _ w.property).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun w => (k _ w.property).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable {B : ℝ}

theorem transverse_w (pm : 0 < m) (tr : Transverse m ℓ a) (b : RayBound ℓ B)
    (w : Ray) (p : Space) :
    Cap (fun y => ⟪V m p,ℓ y⟫) (w:Space) B B := by
  refine (inner_cap (tr.smooth.differentiable (by simp) (w:Space)) (V m p)).weaken ?_ ?_
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound pm p)).trans (b.value w)
  exact (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound pm p)).trans (b.slope w)

theorem transverse_p (pm : 0 < m) (b : RayBound ℓ B) (w : Ray) (p : Space) :
    Cap (fun q => ⟪V m q,ℓ w⟫) p (‖V m p‖*B) ((2/m)*B) := by
  refine (inner_swap ((V_smooth pm).differentiable (by simp) p) (ℓ w)).weaken ?_ ?_
  · exact mul_le_mul_of_nonneg_left (b.value w) (norm_nonneg _)
  exact mul_le_mul (dV pm p) (b.value w) (norm_nonneg _) (by positivity)

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
