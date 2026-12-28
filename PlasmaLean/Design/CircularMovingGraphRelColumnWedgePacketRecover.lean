/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketAnnular

/-! # Testing all slots with a common inner puncture -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

theorem base_annular {B ρ : ℝ} {ψ : ℝ × Space → ℝ} (u : 0 < B) (y : 0 < ρ)
    (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (nψ : ∀ x, 0 ≤ ψ x) :
    Remove.Annular (ψ := ψ) B ρ (baseTests B ρ ψ) := by
  have o := Remove.outer_test u c k
  have e := pulse_test (φ := fun _ => Remove.outer B ψ) y
    (fun _ => o.compact) (fun _ _ _ => o.smooth.contDiffAt)
  refine ⟨e.1,e.2,fun _ z =>
    mul_nonneg (Remove.range ρ z.2.2).1 (Remove.outer_nonneg B (nψ _)),?_⟩
  intro i z a
  have j : Remove.χ ρ z.2.2 ≠ 0 := left_ne_zero_of_mul a
  have m : Remove.outer B ψ z ≠ 0 := right_ne_zero_of_mul a
  refine ⟨lt_of_not_ge fun g => j (Remove.vanish y g),?_,left_ne_zero_of_mul m⟩
  by_contra! l
  simp [Remove.outer,Remove.identity u l] at m

/-- Simultaneous removal for the ordinary comparison and the actual mixed
cone weights. No charge or positivity restriction on the inactive slots. -/
theorem Family.remove_both (v : Family r α R) (n : ℕ)
    {B : ℝ} {ψ : ℝ × Space → ℝ} {K : Set Space}
    (o : 0 < B) (x : R ≤ B)
    (c : ContDiff ℝ ∞ ψ) (u : HasCompactSupport ψ) (y : ∀ x, 0 ≤ ψ x)
    (p : 0 < h) (q : h ≤ Cone.cutoff n) (k : IsCompact K)
    {g₀ g₁ j₀ j₁ : Fin 6 → Domain → ℝ}
    (w₀ : ∀ i, Coefficients T K R (m i) (g₀ i) (j₀ i))
    (w₁ : ∀ i, Coefficients T K R (m i) (g₁ i) (j₁ i))
    {a₀ a₁ : ℝ → ℝ} {J₀ J₁ : ℝ}
    (v₀ : Tendsto a₀ (𝓝[>] 0) (𝓝 J₀)) (v₁ : Tendsto a₁ (𝓝[>] 0) (𝓝 J₁))
    (ann : ∀ᶠ ρ in 𝓝[>] 0,
      Remove.Annular (ψ := ψ) B ρ (baseTests B ρ ψ) →
      Remove.Annular (ψ := ψ) B ρ (v.tests n B h ρ ψ) →
      a₀ ρ ≤ Remove.total T K (planar r) (fun i => diffusive (angle i)) m g₀ j₀
        (baseTests B ρ ψ) ∧
      a₁ ρ ≤ Remove.total T K (planar r) (fun i => diffusive (angle i)) m g₁ j₁
        (v.tests n B h ρ ψ)) :
    J₀ ≤ ∑ i, iterated T K (plain (planar r i) (m i) (g₀ i) ψ) ∧
    J₁ ≤ ∑ i, iterated T K (reduced (planar r i) (angle i) (m i) (g₁ i) (j₁ i)
      ψ (v.test n h i)) := by
  have f₀ := tendsto_finsetSum Finset.univ fun i _ =>
    ((w₀ i).plain_limit r i o x c u k).2
  have f₁ := tendsto_finsetSum Finset.univ fun i _ =>
    (v.recovered (i := i) n (w₁ i) o x c u p q k).2
  refine ⟨le_of_tendsto_of_tendsto v₀ f₀ ?_,le_of_tendsto_of_tendsto v₁ f₁ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,ann] with ρ a l
    exact (l (base_annular o a c u y) (v.annular n p q o a c u y)).1
  · filter_upwards [self_mem_nhdsWithin,ann] with ρ a l
    exact (l (base_annular o a c u y) (v.annular n p q o a c u y)).2

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
