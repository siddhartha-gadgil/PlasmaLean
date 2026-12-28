/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPrepared

/-! # Uniformity over all sufficiently large devices and small errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

/-- If every growing sequence with vanishing preparation error succeeds
on all sufficiently small fixed observation intervals, the intervals can
be fixed before choosing the sequence. Use a diagonal with each of the
bad intervals repeated cofinally. -/
theorem uniform_intervals {E : ℝ → ℝ → ℝ → Type}
    (good : ∀ {d a b}, E d a b → ℝ → Prop)
    (seq : ∀ (d a b : ℕ → ℝ) (r : ∀ n, E (d n) (a n) (b n)),
      Tendsto d atTop atTop → (∀ n, 0 < d n) → Tendsto a atTop (𝓝 0) →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, good (r n) h) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ a, |a| ≤ η → ∀ b, ∀ r : E d a b, good r h := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have p (n) : 0 < δ n := by unfold δ; positivity
  have z : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra bad
  let works (h : ℝ) := ∃ η > (0:ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ a, |a| ≤ η → ∀ b, ∀ r : E d a b, good r h
  have fail : ∃ᶠ h in 𝓝[>] (0:ℝ), ¬ works h := not_eventually.mp bad
  have choose_h (n : ℕ) : ∃ h, 0 < h ∧ h ≤ δ n ∧ ¬ works h := by
    obtain ⟨h,g,u,v⟩ := (fail.and_eventually ((eventually_mem_nhdsWithin
      (a := (0:ℝ)) (s := Ioi 0)).and ((eventually_lt_nhds (p n)).filter_mono
        nhdsWithin_le_nhds))).exists
    exact ⟨h,u,v.le,g⟩
  choose h hp hc hn using choose_h
  have lim : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => (hp n).le) hc z,.of_forall hp⟩
  have choose_bad (n : ℕ) :
      ∃ d ≥ (n:ℝ)+1, ∃ a, |a| ≤ δ n ∧ ∃ b, ∃ r : E d a b, ¬ good r (h (Nat.unpair n).1) := by
    by_contra! u
    exact hn _ ⟨δ n,p n,(eventually_ge_atTop ((n:ℝ)+1)).mono (fun d hd => u d hd)⟩
  choose d pd a pa b r nr using choose_bad
  have large : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (pd n))
      tendsto_natCast_atTop_atTop
  have pos (n) : 0 < d n := lt_of_lt_of_le (by positivity) (pd n)
  have zero : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) pa z
  obtain ⟨i,w⟩ := (lim.eventually (seq d a b r large pos zero)).exists
  obtain ⟨n,u⟩ := eventually_atTop.1 w
  have k := nr (Nat.pair i n)
  rw [Nat.unpair_pair] at k
  exact k (u _ (Nat.right_le_pair i n))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
