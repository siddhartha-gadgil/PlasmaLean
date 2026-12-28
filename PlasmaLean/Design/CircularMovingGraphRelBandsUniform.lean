/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsGeometric

/-! # Uniformity over all small widths and all offsets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

/-- A common upper bound on the launch error and strip widths may be
fixed before the scale. Offsets can vary arbitrarily across the sequence. -/
theorem uniform_strips {E : ℝ → ℝ → ℝ → Type}
    (good : ∀ {d a b}, E d a b → ℝ → ℝ → Prop)
    (seq : ∀ (d a b : ℕ → ℝ) (r : ∀ n, E (d n) (a n) (b n)),
      Tendsto d atTop atTop → (∀ n, 0 < d n) → Tendsto a atTop (𝓝 0) →
      ∀ u z : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) →
      (∀ n, |z n| ≤ 1) → ∀ᶠ n in atTop, good (r n) (u n) (z n)) :
    ∃ η > (0:ℝ), ∀ᶠ d : ℝ in atTop, ∀ a, |a| ≤ η → ∀ b, ∀ r : E d a b,
      ∀ u ∈ Ioc (0:ℝ) η, ∀ z : ℝ, |z| ≤ 1 → good r u z := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have p (n) : 0 < δ n := by unfold δ; positivity
  have z : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra bad
  have choose_bad (n : ℕ) :
      ∃ d ≥ (n:ℝ)+1, ∃ a, |a| ≤ δ n ∧ ∃ b, ∃ r : E d a b,
        ∃ u ∈ Ioc (0:ℝ) (δ n), ∃ z : ℝ, |z| ≤ 1 ∧ ¬ good r u z := by
    by_contra! v
    exact bad ⟨δ n,p n,(eventually_ge_atTop ((n:ℝ)+1)).mono (fun d hd => v d hd)⟩
  choose d pd a pa b r u pu y py nr using choose_bad
  have large : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (pd n))
      tendsto_natCast_atTop_atTop
  have pos (n) : 0 < d n := lt_of_lt_of_le (by positivity) (pd n)
  have zero : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) pa z
  have small := squeeze_zero (fun n => (pu n).1.le) (fun n => (pu n).2) z
  obtain ⟨n,q⟩ := (seq d a b r large pos zero u y (fun n => (pu n).1) small py).exists
  exact nr n q

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
