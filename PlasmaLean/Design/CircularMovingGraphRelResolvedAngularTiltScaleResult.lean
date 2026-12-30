/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleUniform

/-! # Uniform angular tilt at arbitrary scattering rates -/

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

/-- The meridian response controls the physical transverse multiplier.
The constant depends only on mass, transverse data and the scale-invariant
cutoff bound. The scattering rate may vanish. -/
theorem Transverse.scales (tr : Transverse m ℓ a) (pm : 0 < m) :
    Scales m ℓ a := by
  intro D pd
  obtain ⟨B,b⟩ := Scale.ray_bound tr
  let C := max (2*B) (B*(D+9)*m⁻¹)
  have c₁ : 2*B ≤ C := le_max_left _ _
  have c₂ : B*(D+9)*m⁻¹ ≤ C := le_max_right _ _
  have pB := b.nonneg
  have c : ∀ w : Ray, ‖ℓ w‖ ≤ C :=
    fun w => (b.value w).trans ((show B ≤ 2*B by linarith).trans c₁)
  refine ⟨C,(show 0 ≤ 2*B by positivity).trans c₁,?_⟩
  intro χ ρ cut r R M N ε f _ hR pM pN _ h α pα
  exact ⟨Scale.smooth pm tr cut h α,
    fun w _ nz k => Scale.launch tr pm cut h hR.2 pα w (c w) nz k,
    fun _ pξ w _ nz k => Scale.residual tr pm cut h pξ pα w (c w) nz k,
    fun _ pξ w _ nz k => Scale.bound pm tr b c₁ c₂ cut pd h pM pN pα pξ w nz k⟩

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
