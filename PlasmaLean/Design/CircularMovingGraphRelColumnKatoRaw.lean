/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoRight

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

theorem raw (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (c : Probe T K χ) (p : 0 < η) (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) N)
    (w : ContDiff ℝ 1 (Function.uncurry W)) (v : ∀ t, SpinFree (W t)) :
    (∫ t in Ioc 0 T, ∫ x, lhsRaw χ W (speciesPhase r i) (speciesFlow r i) t x) ≤
      (∫ x, χ 0 x * |seedProfile l r₀ Z i x-W 0 x|) +
      ∫ t in Ioc 0 T, ∫ x, rhsRaw χ W (slice (Q i)) (speciesFlow r i) t x := by
  obtain ⟨b,h,d₁,d₂⟩ := commutators r c.compact p s (fun _ => α)
  have y := path_rhs r src b i c w pα s h (d₁ i) (d₂ i)
  have : stages.NeBot := by
    constructor
    intro e
    have j : ∀ᶠ _ in stages, False := by simp [e]
    rw [stages,eventually_curry_iff] at j
    exact j.exists.choose_spec.exists.choose_spec
  apply le_of_tendsto_of_tendsto (path_lhs r b i c w)
    ((path_initial b i c w l r₀ Z).add y)
  filter_upwards [stage_left.eventually (eventually_gt_atTop 0)] with m hm
  exact (comparison r src i law pα (mul_pos (b.window m.2).1 (b.positive m.2)) (b.positive m.2)
    hm c (fun x j => (mul_le_mul_of_nonneg_left (h m.2).le (by norm_num : (0:ℝ) ≤ 2)).trans
      (s x j).1) w v).2.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
