/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleEstimate

/-! # Uniform rates independent of the momentum cutoff -/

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

theorem bound {B C : ℝ} (pm : 0 < m) (tr : Transverse m ℓ a) (b : RayBound ℓ B)
    (c₁ : 2*B ≤ C) (c₂ : B*(D+9)*m⁻¹ ≤ C) (cut : Cut χ ρ D)
    (pd : 0 ≤ D) (h : Approximation r R M N ε f)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (pα : 0 ≤ α) (pξ : 0 ≤ ξ)
    (w : Ray) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    let d := C * (if ‖V m p‖ ≤ r then M else N) * ν α p * (1+ν α p*ξ) *
      Real.exp (-(ν α p*ξ))
    |scaled m α ℓ χ f ξ w p| ≤ d ∧
      ‖fderiv ℝ (fun y => scaled m α ℓ χ f ξ y p) (w:Space)‖ ≤ d ∧
      ‖fderiv ℝ (scaled m α ℓ χ f ξ w) p‖ ≤ d := by
  let F := envelope r M N ‖V m p‖ (ν α p * ξ)
  have pF : 0 ≤ F := envelope_nonneg pM pN _ _ _
  have pn := nonnegative pα p
  have pb := b.nonneg
  have pc : 0 ≤ C := (show 0 ≤ 2*B by positivity).trans c₁
  have c : 2*B ≤ C*(1+ν α p*ξ) := c₁.trans
    (le_mul_of_one_le_right pc (le_add_of_nonneg_right (mul_nonneg pn pξ)))
  have a := angular pm tr b cut h pα pξ w nz k
  have g := momentum pm b cut pd h pM pN pα pξ w nz k
  dsimp only
  rw [show C * (if ‖V m p‖ ≤ r then M else N) * ν α p * (1+ν α p*ξ) *
      Real.exp (-(ν α p*ξ)) = C*(1+ν α p*ξ)*ν α p*F by unfold F envelope; ring]
  refine ⟨a.val.trans ?_,a.slope.trans ?_,g.trans ?_⟩
  · rw [mul_comm (ν α p) B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((show B ≤ 2*B by linarith).trans c) pn) pF
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c pn) pF
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c₂ (by positivity)) pn) pF

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
