/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryWeak

/-! # All-time kinetic data on a closed interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every


structure Traces (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (S L R M : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State)
    (u : ℝ → Space → Cell) : Prop where
  meas : StronglyMeasurable (Function.uncurry u)
  box : ∀ t x, Box M (u t x)
  fuel : ∀ t x, Ceiling fuels P.A (u t x)
  support : ∀ t x, ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u t x y = 0
  spatial : ∀ t x, x ∉ closedBall (0:Space) R → u t x = 0
  ae : ∀ᵐ z ∂(volume.restrict (Ioc 0 S)).prod (volume : Measure Space),
    u z.1 z.2 = Transport.stateAt L g z.1 z.2
  slices : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x, u t x = Transport.stateAt L g t x
  trace : ∀ t ∈ Icc 0 S, ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    (∫ x, integralTest (Sample.cellTest φ (WithLp.toLp 2 (t,x))) (u t x)) =
      kineticRHS b P m q rate t L g x₀ U H J φ

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
