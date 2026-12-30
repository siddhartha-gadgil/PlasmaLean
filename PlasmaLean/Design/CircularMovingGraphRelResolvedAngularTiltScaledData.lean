/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeridian

/-! # The transverse velocity reduction at a positive momentum cutoff -/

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

/-- Frozen near the origin. The derivative bound is scale invariant. -/
structure Cut (χ : ℝ → ℝ) (ρ D : ℝ) : Prop where
  pos : 0 < ρ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ s, χ s ∈ Icc (0:ℝ) 1
  low : ∀ s ≤ ρ, χ s = 0
  high : ∀ s ≥ 2*ρ, χ s = 1
  slope : ∀ s > (0:ℝ), s * |deriv χ s| ≤ D

/-- A normal symbol with only a scalar and a transverse part. -/
structure Transverse (m : ℝ) (ℓ : Space → Space) (a : Space → Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ℓ
  ortho : ∀ w : Ray, ⟪(w:Space),ℓ w⟫ = 0
  row : ∀ w : Ray, ∃ c : ℝ, ∀ p : Space, p ≠ 0 →
    a w p = c + ⟪V m p,ℓ w⟫ * (1 - ‖V m p‖ * (-⟪p,(w:Space)⟫/‖p‖))⁻¹

def scaled (m α : ℝ) (ℓ : Space → Space) (χ : ℝ → ℝ) (f : Response)
    (ξ : ℝ) (w p : Space) : ℝ :=
  let ν := α / ‖p‖^3
  χ ‖p‖ * ν * ⟪V m p,ℓ w⟫ * f ‖V m p‖ (ν*ξ) (-⟪p,w⟫/‖p‖)

structure Scaled (m α : ℝ) (ℓ : Space → Space) (a : Space → Space → ℝ)
    (χ : ℝ → ℝ) (f : Response) (r R M N ε C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Space × Space => scaled m α ℓ χ f z.1 z.2.1 z.2.2)
  launch : ∀ w : Ray, ∀ p : Space, p ≠ 0 → ‖V m p‖ ≤ R →
    let ν := α / ‖p‖^3
    |(1 + ⟪V m p,(w:Space)⟫) * scaled m α ℓ χ f 0 w p -
      χ ‖p‖ * ν * AngleTest.lap (a w) p| ≤ χ ‖p‖ * ν * C * ε
  residual : ∀ ξ ≥ (0:ℝ), ∀ w : Ray, ∀ p : Space, p ≠ 0 → ‖V m p‖ ≤ R →
    let ν := α / ‖p‖^3
    |(1 + ⟪V m p,(w:Space)⟫) * deriv (fun s => scaled m α ℓ χ f s w p) ξ -
      ν * AngleTest.lap (scaled m α ℓ χ f ξ w) p| ≤ χ ‖p‖ * ν^2 * C * ε
  bound : ∀ ξ ≥ (0:ℝ), ∀ w : Ray, ∀ p : Space, p ≠ 0 → ‖V m p‖ ≤ R →
    let ν := α / ‖p‖^3
    let D := C * (if ‖V m p‖ ≤ r then M else N) * ν * (1+ν*ξ) * Real.exp (-(ν*ξ))
    |scaled m α ℓ χ f ξ w p| ≤ D ∧
      ‖fderiv ℝ (fun y => scaled m α ℓ χ f ξ y p) (w:Space)‖ ≤ D ∧
      ‖fderiv ℝ (scaled m α ℓ χ f ξ w) p‖ ≤ D

def Scales (m : ℝ) (ℓ : Space → Space) (a : Space → Space → ℝ) : Prop :=
  ∀ D ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {χ : ℝ → ℝ} {ρ : ℝ}, Cut χ ρ D →
    ∀ {r R M N ε : ℝ} {f : Response}, r ∈ Ico (0:ℝ) 1 → R ∈ Ico (0:ℝ) 1 →
    0 ≤ M → 0 ≤ N → 0 < ε → Approximation r R M N ε f →
    ∀ α ≥ (0:ℝ), Scaled m α ℓ a χ f r R M N ε C

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
