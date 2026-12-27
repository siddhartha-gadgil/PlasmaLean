/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMajor
public import PlasmaLean.Design.CircularMovingGraphRelColumnChain
public import PlasmaLean.Design.CircularMovingGraphRelColumnWindow

/-! # Combining the six species estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def SlotEstimate (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ η ε : ℝ, 0 < η → η ≤ ε → ε ≤ 1 →
    η ≤ ε^2/2 → η ≤ c*ε → ∀ v, Accept α ε v → ∀ ψ, Terminal T ψ →
    (∀ t ∈ Icc 0 T, deriv ψ t ≤ 0) →
    (∫ t in Ioc 0 T, (-deriv ψ t) * Variation.A η v (speciesPhase r i t)) ≤
      C*(1+log (1/ε)) + C * ∫ t in Ioc 0 T, ψ t *
        (Variation.A η v (speciesPhase r i t) + Variation.A η v (slice (Q i) t))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
