/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFiber
public import PlasmaLean.Design.CircularMovingGraphRelLaunchBall

/-! # Local source data for the smoothed reacting six-species equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


abbrev Cell := RelFiber.Fiber 1
def fuels : Set (Fin 6) := {i | i = 0 ∨ i = 1}

/-- Data to be checked at a single spatial point. The operator is the
full gain after the constant loss shift, before angular scattering. -/
structure Source (q : Fin 6 → ℝ) (T ρ M N P : ℝ) (G : ℝ → Cell → Cell) where
  K : ℝ≥0
  joint : Continuous (fun z : ℝ × Cell => G z.1 z.2)
  lip : ∀ t, LipschitzWith K (G t)
  zero : ∀ t, G t 0 = 0
  safe : Safe G K T ρ M N
  consumes : FiberConsumes fuels M T ρ M N G
  charged : ∀ t ∈ Icc 0 T, ∀ u, Box (M+t*N) u →
    (∫ y, G t u y * q y.1 ∂Species.μ) = ρ * ∫ y, u y * q y.1 ∂Species.μ
  reach : ∀ t ∈ Icc 0 T, ∀ r ≥ P, ∀ u : Cell,
    (∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 r → u y = 0) →
    ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 r → G t u y = 0

variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    (a : Source q T ρ M N P G)
    {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

namespace Source

def spatial : ℝ → Total → Total := RelFiber.lift ENNReal.one_ne_top a.joint a.lip a.zero

def gain (δ : ℝ) := rotateGain h δ a.spatial

theorem bounded (d : 0 < δ) :
    Safe (a.gain h δ) (a.K + ‖δ⁻¹ • (multi h δ).mix 1‖₊) T (ρ+δ⁻¹) M N :=
  (RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe).rotate h d

theorem local_gain (δ : ℝ) : Local (a.gain h δ) T :=
  (RelFiber.lift_local a.joint a.lip a.zero T).rotate h δ

theorem conserved (δ : ℝ) : Conserves q T (ρ+δ⁻¹) M N (a.gain h δ) :=
  (RelFiber.lift_conserves a.joint a.lip a.zero q a.charged).rotate h δ

theorem momentum (δ : ℝ) : MomentumLocal P T (a.gain h δ) :=
  rotate_momentum h (RelFiber.lift_momentum a.joint a.lip a.zero a.reach) δ

theorem capped (d : 0 < δ) : Consumes fuels M T (ρ+δ⁻¹) M N (a.gain h δ) :=
  (a.consumes.lift a.joint a.lip a.zero).rotate h d

end Source

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
