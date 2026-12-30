/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleRay

/-! # Momentum and angular derivatives of the scaled response -/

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

theorem response_w (h : Approximation r R M N ε f) (pα : 0 ≤ α)
    (pξ : 0 ≤ ξ) (w : Ray) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    let F := envelope r M N ‖V m p‖ (ν α p * ξ)
    Cap (fun y => f ‖V m p‖ (ν α p * ξ) (z p y)) (w:Space) F F := by
  have d := z_w w nz
  have i := response (A:=0) (B:=0) h (differentiableAt_const (‖V m p‖))
    (differentiableAt_const (ν α p * ξ)) d.diff ⟨norm_nonneg _,k⟩
    (mul_nonneg (nonnegative pα _) pξ) (direction w nz) (by simp) (by simp) d.slope
  simpa only [add_zero,zero_add,one_mul] using i

theorem response_p (pm : 0 < m) (h : Approximation r R M N ε f) (pα : 0 ≤ α)
    (pξ : 0 ≤ ξ) (w : Ray) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    let F := envelope r M N ‖V m p‖ (ν α p * ξ)
    Cap (fun q => f ‖V m q‖ (ν α q * ξ) (z q w)) p F
      ((2/m + 3 * ν α p / ‖p‖ * ξ + 2/‖p‖)*F) := by
  have d := z_p w nz
  have c := clock pα pξ nz
  exact response h (((V_smooth pm).differentiable (by simp) p).norm ℝ (speed_ne pm nz))
    c.diff d.diff ⟨norm_nonneg _,k⟩ (mul_nonneg (nonnegative pα _) pξ)
    (direction w nz) (dv pm _) c.slope d.slope

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
