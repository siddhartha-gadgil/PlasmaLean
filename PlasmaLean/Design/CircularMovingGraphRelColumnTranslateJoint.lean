/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslatePath

/-! # A common sequence for all transport and angular errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {K : Set (ℝ × Y)} {F : ℝ × Y → ℝ}

variable (r : Realization T e M P D Z L d par angle H l r₀)

/-- All six species and all generator axes share the same sequence,
including simultaneous cutoffs of the inverse-cube angular rates. -/
theorem commutators {η R : ℝ} {A : Set Y} (k : IsCompact A)
    (p : 0 < η) (s : ∀ x ∈ A, ‖x.2‖ ∈ Icc (2*η) R) (α : Fin 6 → ℝ) :
    ∃ b : ScalePath, (∀ n, b.δ n < η) ∧
      (∀ i, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in A,
        |driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t) x|) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in A,
        |spinError (speciesPhase r i t) (b.k n) (softRate (α i) (b.δ n)) j x|^2)
        atTop (𝓝 0)) := by
  let f (i : Fin 6) (a δ : ℝ) := ∫ t in Ioc 0 T, ∫ x in A,
    |driftError (speciesPhase r i t) (rectangle (a*δ) δ) (speciesFlow r i t) x|
  let g (w : Fin 6 × Fin 3) (a δ : ℝ) := ∫ t in Ioc 0 T, ∫ x in A,
    |spinError (speciesPhase r w.1 t) (rectangle (a*δ) δ) (softRate (α w.1) δ) w.2 x|^2
  have h (i : Fin 6) : ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      f i a δ ≤ ε + C*a := by
    have c : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
    obtain ⟨C,_,b⟩ := signal r i k (species_meas r i) c
      (ae_of_all _ fun z => by rw [← Real.norm_eq_abs]; exact species_bound r i z.1 z.2)
    exact ⟨C,fun a ha ε hε => (b a ha ε hε).mono fun _ j => j.2⟩
  have l (w : Fin 6 × Fin 3) (a : ℝ) (b : a ∈ Ioc (0:ℝ) 1) :
      Tendsto (g w a) (𝓝[>] 0) (𝓝 0) := spin_limit r k p s w.1 (α w.1) b.1 b.2 w.2
  have u (i : Fin 6) (a δ : ℝ) : 0 ≤ f i a δ :=
    integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  have v (w : Fin 6 × Fin 3) (a δ : ℝ) : 0 ≤ g w a δ :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨b,d,y,z⟩ := ScalePath.select f g u v h l p
  exact ⟨b,d,y,fun i j => z (i,j)⟩

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
