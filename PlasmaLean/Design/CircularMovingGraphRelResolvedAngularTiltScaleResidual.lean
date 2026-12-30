/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleLap

/-! # Pointwise launch and interior errors after physical rescaling -/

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

variable {C : ℝ}

theorem row_bound (pm : 0 < m) (w : Ray) (p : Space)
    (h : ‖ℓ w‖ ≤ C) : |⟪V m p,ℓ w⟫| ≤ C :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (Average.V_bound pm p)).trans h)

theorem launch (tr : Transverse m ℓ a) (pm : 0 < m) (cut : Cut χ ρ D)
    (h : Approximation r R M N ε f) (v : R < 1) (pα : 0 ≤ α)
    (w : Ray) (b : ‖ℓ w‖ ≤ C) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    |(1 + ⟪V m p,(w:Space)⟫) * scaled m α ℓ χ f 0 w p -
      χ ‖p‖ * ν α p * AngleTest.lap (a w) p| ≤ χ ‖p‖ * ν α p * C * ε := by
  have z₀ := h.start _ ⟨norm_nonneg _,k⟩ _ (direction w nz)
  rw [speed_identity pm nz,launch_lap tr pm w nz (k.trans_lt v)]
  have e := mul_nonneg (cut.range ‖p‖).1 (nonnegative pα p)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (row_bound pm w p b) z₀ (abs_nonneg _) ((norm_nonneg _).trans b)) e |>.trans_eq
      (show χ ‖p‖ * ν α p * (C*ε) = _ by ring))
  conv_rhs => rw [← abs_mul,← abs_of_nonneg e,← abs_mul]
  congr 1
  simp only [scaled,ν,z,mul_zero]
  ring

theorem residual (tr : Transverse m ℓ a) (pm : 0 < m) (cut : Cut χ ρ D)
    (h : Approximation r R M N ε f) (pξ : 0 ≤ ξ) (pα : 0 ≤ α)
    (w : Ray) (b : ‖ℓ w‖ ≤ C) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    |(1 + ⟪V m p,(w:Space)⟫) * deriv (fun t => scaled m α ℓ χ f t w p) ξ -
      ν α p * AngleTest.lap (scaled m α ℓ χ f ξ w) p| ≤ χ ‖p‖ * (ν α p)^2 * C * ε := by
  have z₀ := h.shift _ ⟨norm_nonneg _,k⟩ _ (mul_nonneg (nonnegative pα p) pξ) _ (direction w nz)
  rw [speed_identity pm nz,response_lap tr pm w h nz,clock_derivative h]
  have e := mul_nonneg (cut.range ‖p‖).1 (sq_nonneg (ν α p))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (row_bound pm w p b) z₀ (abs_nonneg _) ((norm_nonneg _).trans b)) e |>.trans_eq
      (show χ ‖p‖ * (ν α p)^2 * (C*ε) = _ by ring))
  conv_rhs => rw [← abs_mul,← abs_of_nonneg e,← abs_mul]
  congr 1
  ring

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
