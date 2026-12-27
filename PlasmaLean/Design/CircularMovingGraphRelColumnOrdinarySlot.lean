/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnOrdinaryBound

/-! # Ordinary weights in the two-point entropy estimate -/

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

/-- The ordinary part of the multiplier has uniformly controlled integral at each time,
with a coefficient independent even of the chosen species and realization. -/
theorem ordinary_bound (i : Fin 6) {R : ℝ} (p : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η ε : ℝ, 0 < η → η ≤ ε → ε ≤ 1 →
      ∀ v, Variation.Weight ε v → ∀ t,
      Integrable (ordinary R η v (speciesPhase r i) t) ∧
      (∫ x, ordinary R η v (speciesPhase r i) t x) ≤
        B * (1 + log (1/ε) + Variation.A η v (speciesPhase r i t)) :=
  ⟨_,ordinaryPrice_pos p,fun _ _ h q b _ w t =>
    ordinary_slot (species_meas r i) t (Variation.species_slot r i t) p w h q b⟩

theorem ordinary_time (i : Fin 6) {R η ε : ℝ} (p : 0 < R)
    (h : 0 < η) (q : η ≤ ε) (b : ε ≤ 1) {v : ℝ → ℝ} (w : Variation.Weight ε v) :
    JointInt T (ordinary R η v (speciesPhase r i)) :=
  ordinary_joint (species_meas r i) (Variation.species_slot r i) w h q b p T

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
