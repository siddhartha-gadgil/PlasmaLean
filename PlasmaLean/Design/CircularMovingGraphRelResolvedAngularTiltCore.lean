/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaledData

/-! # The scaled multiplier in the protected momentum origin -/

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

variable {χ : ℝ → ℝ} {ρ D : ℝ}

theorem Cut.zero_derivatives (b : Cut χ ρ D) (m α : ℝ) (ℓ : Space → Space) (f : Response)
    (ξ : ℝ) (w p : Space) (hp : ‖p‖ < ρ) :
    scaled m α ℓ χ f ξ w p = 0 ∧
    fderiv ℝ (fun y => scaled m α ℓ χ f ξ y p) w = 0 ∧
    fderiv ℝ (scaled m α ℓ χ f ξ w) p = 0 := by
  have v : (fun y => scaled m α ℓ χ f ξ y p) = fun _ : Space => (0:ℝ) := by
    funext y
    simp [scaled,b.low _ hp.le]
  have g : scaled m α ℓ χ f ξ w =ᶠ[𝓝 p] fun _ : Space => (0:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with y h
    simp [scaled,b.low _ h.le]
  rw [v,g.fderiv_eq]
  simp [scaled,b.low _ hp.le]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
