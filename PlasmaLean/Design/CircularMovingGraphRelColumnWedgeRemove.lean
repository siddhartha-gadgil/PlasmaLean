/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveBallistic

/-! # Removal of the puncture in both six-species comparison inequalities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h B : ℝ} {K : Set Space}
    {ψ : ℝ × Space → ℝ}


variable (v : ∀ i, Profile r i R)

def baseTests (B ρ : ℝ) (ψ : ℝ × Space → ℝ) : Pulse.Weight :=
  fun _ => mask ρ (outer B ψ)

def correctedTests (B ε h ρ : ℝ) (ψ : ℝ × Space → ℝ) : Pulse.Weight :=
  fun i => mask ρ (outer B ψ * (v i).weight ε h)

structure Annular {ψ : ℝ × Space → ℝ} (B ρ : ℝ) (φ : Pulse.Weight) : Prop where
  test : Pulse.Test φ
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  nonneg : ∀ i z, 0 ≤ φ i z
  support : ∀ i z, φ i z ≠ 0 →
    ρ < ‖z.2.2‖ ∧ ‖z.2.2‖ < 2*B ∧ ψ (location z) ≠ 0

theorem annular {ρ : ℝ} (d : 0 < B) (j : 0 < ρ)
    (c : ContDiff ℝ ∞ ψ) (u : HasCompactSupport ψ) (n : ∀ x, 0 ≤ ψ x)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε) :
    Annular (ψ := ψ) B ρ (baseTests B ρ ψ) ∧
    Annular (ψ := ψ) B ρ (correctedTests v B ε h ρ ψ) := by
  have o := outer_test d c u
  have t : ∀ z : Domain, outer B ψ z ≠ 0 →
      ‖z.2.2‖ < 2*B ∧ ψ (location z) ≠ 0 := by
    intro z y
    refine ⟨?_,left_ne_zero_of_mul y⟩
    by_contra! l
    simp [outer,identity d l] at y
  have x : ∀ z : Domain, χ ρ z.2.2 ≠ 0 → ρ < ‖z.2.2‖ :=
    fun z y => lt_of_not_ge fun g => y (vanish j g)
  have e := pulse_test (φ := fun _ => outer B ψ) j (fun _ => o.compact)
    (fun _ _ _ => o.smooth.contDiffAt)
  have f := pulse_test (φ := fun i => outer B ψ * (v i).weight ε h) j
    (fun _ => o.compact.mul_right)
    (fun i z y => o.smooth.contDiffAt.mul ((v i).smooth a p z y))
  refine ⟨⟨e.1,e.2,fun _ z => mul_nonneg (range ρ z.2.2).1 (outer_nonneg B (n _)),
    fun _ z y => ⟨x z (left_ne_zero_of_mul y),t z (right_ne_zero_of_mul y)⟩⟩,
    ⟨f.1,f.2,?_,?_⟩⟩
  · intro i z
    have w : 0 ≤ (v i).weight ε h z :=
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Compensated.wp _ _)).trans
        ((v i).sandwich ε p.le (q.trans b) z).1
    exact mul_nonneg (range ρ z.2.2).1 (mul_nonneg (outer_nonneg B (n _)) w)
  · intro i z y
    exact ⟨x z (left_ne_zero_of_mul y),t z (left_ne_zero_of_mul (right_ne_zero_of_mul y))⟩

/-- The two input inequalities hold only for smooth annular tests. The
comparison costs may depend on the puncture scale. The distributional
conclusions use the exact spacetime multiplier with neither radial cutoff. -/
theorem remove_both
    (d : 0 < B) (x : R ≤ B)
    (c : ContDiff ℝ ∞ ψ) (u : HasCompactSupport ψ) (n : ∀ x, 0 ≤ ψ x)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε) (k : IsCompact K)
    {m g₀ g₁ j₀ j₁ : Fin 6 → Domain → ℝ}
    (w₀ : ∀ i, Coefficients T K R (m i) (g₀ i) (j₀ i))
    (w₁ : ∀ i, Coefficients T K R (m i) (g₁ i) (j₁ i))
    {a₀ a₁ : ℝ → ℝ} {J₀ J₁ : ℝ}
    (v₀ : Tendsto a₀ (𝓝[>] 0) (𝓝 J₀)) (v₁ : Tendsto a₁ (𝓝[>] 0) (𝓝 J₁))
    (ann : ∀ᶠ ρ in 𝓝[>] 0,
      Annular (ψ := ψ) B ρ (baseTests B ρ ψ) →
      Annular (ψ := ψ) B ρ (correctedTests v B ε h ρ ψ) →
      a₀ ρ ≤ total T K (planar r) (fun i => diffusive (angle i)) m g₀ j₀ (baseTests B ρ ψ) ∧
      a₁ ρ ≤ total T K (planar r) (fun i => diffusive (angle i)) m g₁ j₁
        (correctedTests v B ε h ρ ψ)) :
    J₀ ≤ ∑ i, iterated T K (plain (planar r i) (m i) (g₀ i) ψ) ∧
    J₁ ≤ ∑ i, iterated T K (reduced (planar r i) (angle i) (m i) (g₁ i) (j₁ i)
      ψ ((v i).weight ε h)) := by
  have f₀ := tendsto_finsetSum Finset.univ fun i _ =>
    ((w₀ i).plain_limit r i d x c u k).2
  have f₁ := tendsto_finsetSum Finset.univ fun i _ =>
    ((v i).weighted_limit (w₁ i) d x c u a b p q k).2
  refine ⟨le_of_tendsto_of_tendsto v₀ f₀ ?_,le_of_tendsto_of_tendsto v₁ f₁ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,ann] with ρ y l
    obtain ⟨s,t⟩ := annular v d y c u n a b p q
    exact (l s t).1
  · filter_upwards [self_mem_nhdsWithin,ann] with ρ y l
    obtain ⟨s,t⟩ := annular v d y c u n a b p q
    exact (l s t).2

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
