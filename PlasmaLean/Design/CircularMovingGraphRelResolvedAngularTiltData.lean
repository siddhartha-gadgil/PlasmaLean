/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularNormal

/-! # Shifted angular tests for a fixed retarded momentum split -/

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

open RelJump

/-- The shift `ξ` is measured in light travel time. At fixed `ξ` the new
test is the same light-ray test, with the shortened time `t-ξ` and scalar
multiplier `b ξ i w p`. The coefficient of the normal derivative in its
streaming is `1 + ⟪V,w⟫`. The two residuals below are the boundary and
interior terms after integration by parts in `ξ`. -/
abbrev Kernel := ℝ → Fin 6 → Space → Space → ℝ

def launchError (m : Fin 6 → ℝ) (a : Symbol) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (b : Kernel) (i : Fin 6) (w p : Space) : ℝ :=
  (1 + ⟪V (m i) p,w⟫) * b 0 i w p -
    AngleTest.operator (normal m a i w) p (rate i ‖p‖) δ

def interiorError (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (b : Kernel) (ξ : ℝ) (i : Fin 6) (w p : Space) : ℝ :=
  (1 + ⟪V (m i) p,w⟫) * deriv (fun s => b s i w p) ξ -
    AngleTest.operator (b ξ i w) p (rate i ‖p‖) δ

/-- Angular corrections on a ball and an outer annulus. The small momentum
envelope `J` need only be integrable. The time envelopes `H,G` can be large
pointwise, but their integrals are independent of the angular strengths. -/
structure Control (m : Fin 6 → ℝ) (a : Symbol) (rate : Fin 6 → ℝ → ℝ)
    (A L S M N δ : ℝ) (b : Kernel) (J : Space → ℝ) (H G : ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Space × Space => b z.1 i z.2.1 z.2.2)
  intJ : Integrable J
  nonnegJ : ∀ p, 0 ≤ J p
  boundJ : (∫ p, J p) ≤ M
  contH : Continuous H
  nonnegH : ∀ ξ ∈ Icc (0:ℝ) S, 0 ≤ H ξ
  boundH : (∫ ξ in (0:ℝ)..S, H ξ) ≤ M
  contG : Continuous G
  nonnegG : ∀ ξ ∈ Icc (0:ℝ) S, 0 ≤ G ξ
  boundG : (∫ ξ in (0:ℝ)..S, G ξ) ≤ N
  start : ∀ i (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L →
    |launchError m a rate δ b i w p| ≤ if ‖p‖ ≤ A then J p else N
  shift : ∀ ξ ∈ Icc (0:ℝ) S, ∀ i (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L →
    let D := if ‖p‖ ≤ A then J p * H ξ else G ξ
    |b ξ i w p| ≤ D ∧ ‖fderiv ℝ (fun y => b ξ i y p) (w:Space)‖ ≤ D ∧
      ‖fderiv ℝ (b ξ i w) p‖ ≤ D ∧ |interiorError m rate δ b ξ i w p| ≤ D

/-- The test and the small rotation threshold may be chosen after the
angular strengths. Neither `M` nor `N` may depend on those strengths. -/
def Admits (m : Fin 6 → ℝ) (a : Symbol) : Prop :=
  ∀ A S : ℝ, 1 ≤ A → 0 ≤ S → ∃ M ≥ (0:ℝ), ∀ L : ℝ, ∃ N ≥ (0:ℝ),
    ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) → ∃ h > (0:ℝ), ∃ b J H G,
    ∀ δ ∈ Ioc (0:ℝ) h, Control m a (fun i t => α i / t^3) A L S M N δ b J H G

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
