/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoPenalty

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

theorem combined {G F : ℕ → ℝ → Y → ℝ} {S : ℕ → Fin 3 → ℝ → Y → ℝ}
    (k : IsCompact K) (B D : ℝ)
    (g : ∀ j, Confined T (G j)) (f : ∀ j, Confined T (F j))
    (s : ∀ j i, Confined T (S j i))
    (l : Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x in K, G j t x) atTop (𝓝 0))
    (m : Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x in K, F j t x) atTop (𝓝 0))
    (p : ∀ i, Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x in K, S j i t x) atTop (𝓝 0)) :
    let A := fun j : ℝ × ℕ => fun z : ℝ × Y =>
      B * (G j.2 z.1 z.2 + F j.2 z.1 z.2) + j.1 * (B * D * ∑ i, S j.2 i z.1 z.2)
    (∀ j, Integrable (A j) (box T K)) ∧
      Tendsto (fun j => ∫ z, A j z ∂box T K) stages (𝓝 0) := by
  intro A
  have i := fun j => ((box_int k (g j)).add (box_int k (f j))).const_mul B
  have q (j) := integrable_finsetSum Finset.univ (fun r _ => box_int k (s j r))
  refine ⟨fun j => (i _).add (((q j.2).const_mul (B*D)).const_mul j.1),?_⟩
  have b := tendsto_finsetSum Finset.univ (fun r _ => p r)
  simp only [Finset.sum_const_zero] at b
  have y := b.const_mul (B*D)
  simp only [mul_zero] at y
  have a := (((l.add m).const_mul B).comp stage_right).add (stage_mul y)
  simp only [add_zero,mul_zero,Function.comp_def] at a
  apply a.congr
  intro j
  unfold A
  erw [integral_add (i j.2) (((q j.2).const_mul (B*D)).const_mul j.1),
    integral_const_mul,integral_add (box_int k (g j.2)) (box_int k (f j.2)),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun r _ => box_int k (s j.2 r))]
  simp only [Function.uncurry]
  simp_rw [box_eq k (g _),box_eq k (f _),box_eq k (s _ _)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
