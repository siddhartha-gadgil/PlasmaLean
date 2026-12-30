/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCeiling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCore

/-! # Pointwise bounds from a radial envelope -/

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

open Real
variable {m : ℝ} {α : Fin 6 → ℝ} {ℓ : Space → Space} {a : Space → Space → ℝ}
  {χ : ℝ → ℝ} {f : Response} {r R M N ε C ρ D ξ K S U B : ℝ} {i : Fin 6}

theorem Scaled.region (s : Scaled m (α i) ℓ a χ f r R M N ε C)
    (cut : Cut χ ρ D) (ha : 0 ≤ α i) {H : ℝ → ℝ} (cap : Ceiling K S U ρ B α H)
    (x : 0 ≤ ξ) (w : Ray) (p : Space) (np : p ≠ 0) (l : ‖p‖ ≤ K)
    (v : ‖V m p‖ ≤ R) (u : C * (if ‖V m p‖ ≤ r then M else N) ≤ U)
    {d : ℝ} (d₀ : 0 ≤ d) (ratio : H ξ ≤ ‖p‖^2*d) :
    let b := scaled m (α i) ℓ χ f
    |b ξ w p| ≤ d ∧ ‖fderiv ℝ (fun y => b ξ y p) (w:Space)‖ ≤ d ∧
      ‖fderiv ℝ (b ξ w) p‖ ≤ d := by
  intro b
  by_cases g : ‖p‖ < ρ
  · obtain ⟨j,k,n⟩ := cut.zero_derivatives m (α i) ℓ f ξ w p g
    dsimp [b]
    rw [j,k,n,abs_zero,norm_zero]
    exact ⟨d₀,d₀,d₀⟩
  let ν := α i/‖p‖^3
  have pn := norm_pos_iff.mpr np
  have pv : 0 ≤ ν := by unfold ν; positivity
  have b₀ : C * (if ‖V m p‖ ≤ r then M else N) * ν * (1+ν*ξ) * exp (-(ν*ξ)) ≤ d := by
    apply (mul_le_mul_iff_right₀ (pow_pos pn 2)).mp
    apply le_trans _ ((cap.bound i _ ⟨le_of_not_gt g,l⟩ ξ x).trans ratio)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right u pv) (by positivity)) (exp_pos _).le
  obtain ⟨b₁,b₂,b₃⟩ := s.bound ξ x w p np v
  exact ⟨b₁.trans b₀,b₂.trans b₀,b₃.trans b₀⟩

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
