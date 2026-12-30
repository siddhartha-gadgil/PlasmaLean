/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleResult
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapUniform

/-! # The sub-cutoff response and its angular jumps vanish -/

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

theorem Cut.low_value (cut : Cut χ ρ D) (m α : ℝ) (ℓ : Space → Space) (f : Response)
    (ξ : ℝ) (w : Space) {p : Space} (l : ‖p‖ ≤ ρ) : scaled m α ℓ χ f ξ w p = 0 := by
  simp [scaled,cut.low _ l]

theorem Cut.low_operator (cut : Cut χ ρ D) (m α : ℝ) (ℓ : Space → Space) (f : Response)
    (ξ : ℝ) (w : Space) {p : Space} (l : ‖p‖ ≤ ρ) (n δ : ℝ) :
    AngleTest.operator (scaled m α ℓ χ f ξ w) p n δ = 0 := by
  have h (t : ℝ) (k : Turn) : scaled m α ℓ χ f ξ w (turn t k p) = 0 :=
    cut.low_value m α ℓ f ξ w (((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (turn_norm_sq t k p)).trans_le l)
  simp [AngleTest.operator,h,cut.low_value m α ℓ f ξ w l]

theorem Cut.low_shift (cut : Cut χ ρ D) (m α : ℝ) (ℓ : Space → Space) (f : Response)
    (ξ : ℝ) (w : Space) {p : Space} (l : ‖p‖ ≤ ρ) :
    deriv (fun s => scaled m α ℓ χ f s w p) ξ = 0 := by
  simp [cut.low_value m α ℓ f _ w l]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
