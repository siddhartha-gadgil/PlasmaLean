/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScalePrice

/-! # Envelope estimates on the physical multiplier -/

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

theorem envelope_nonneg (m : 0 ≤ M) (n : 0 ≤ N) (r v t : ℝ) :
    0 ≤ envelope r M N v t :=
  mul_nonneg (by split <;> assumption) (Real.exp_pos _).le

theorem angular {B : ℝ} (pm : 0 < m) (tr : Transverse m ℓ a) (b : RayBound ℓ B)
    (cut : Cut χ ρ D) (h : Approximation r R M N ε f) (pα : 0 ≤ α)
    (pξ : 0 ≤ ξ) (w : Ray) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    let F := envelope r M N ‖V m p‖ (ν α p * ξ)
    Cap (fun y => scaled m α ℓ χ f ξ y p) (w:Space) (ν α p*B*F) (2*B*ν α p*F) := by
  have j := nonnegative pα p
  have l : |χ ‖p‖ * ν α p| ≤ ν α p := by
    rw [abs_of_nonneg (mul_nonneg (cut.range _).1 j)]
    exact mul_le_of_le_one_left j (cut.range _).2
  have t := ((Cap.const (w:Space) l).mul (transverse_w pm tr b w p)).mul
    (response_w h pα pξ w nz k)
  refine t.weaken le_rfl (le_of_eq ?_)
  ring

theorem momentum {B : ℝ} (pm : 0 < m) (b : RayBound ℓ B)
    (cut : Cut χ ρ D) (pd : 0 ≤ D) (h : Approximation r R M N ε f)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (pα : 0 ≤ α) (pξ : 0 ≤ ξ)
    (w : Ray) (nz : p ≠ 0) (k : ‖V m p‖ ≤ R) :
    let F := envelope r M N ‖V m p‖ (ν α p * ξ)
    ‖fderiv ℝ (scaled m α ℓ χ f ξ w) p‖ ≤
      (B*(D+9)*m⁻¹)*(1+ν α p*ξ)*ν α p*F := by
  have t := (((cutoff cut nz).mul (rate pα nz)).mul (transverse_p pm b w p)).mul
    (response_p pm h pα pξ w nz k)
  exact t.slope.trans (radial_price pm (norm_pos_iff.mpr nz) (nonnegative pα p)
    pξ b.nonneg pd (envelope_nonneg pM pN _ _ _) (Average.V_bound pm _) (speed_size pm _))

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
