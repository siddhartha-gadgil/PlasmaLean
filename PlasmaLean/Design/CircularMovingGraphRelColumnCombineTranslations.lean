/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineUniform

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

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {rate : Fin 6 → ℝ} {B : ℝ}

/-- All three forms, with a common constant. Exceptional times in the
dyadic conclusion are independent of the scale and displacement. -/
structure Translations (rate : Fin 6 → ℝ) (B : ℝ) : Prop where
  weighted : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : Fin 6 → ℝ → ℝ,
    (∀ i, Accept (rate i) ε (v i)) →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s : Y, ‖s‖ ≤ ε →
      Variation.translated r v t s ≤ B * (1+log (1/ε)) * ‖s‖
  flat : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s : Y, ‖s‖ ≤ 1 →
    Variation.translated r (fun _ _ => 1) t s ≤ B * ‖s‖
  dyadic : ∀ v : ℕ → Fin 6 → ℝ → ℝ,
    (∀ n i, Accept (rate i) (Variation.dyadicScale n) (v n i)) →
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, ∀ s : Y, ‖s‖ ≤ Variation.dyadicScale n →
      Variation.translated r (v n) t s ≤ B * (1+log (1/Variation.dyadicScale n)) * ‖s‖

theorem translations_of_bound (u : UniformBound r rate B) :
    Translations r rate (Variation.chainCost B) := by
  constructor
  · intro ε pe le v h
    obtain ⟨δ,p,d⟩ := u ε pe le v h
    exact Variation.translated_bound r (fun i => (h i).kind) pe le p d
  · obtain ⟨δ,p,d⟩ := u 1 one_pos le_rfl (fun _ _ => 1) (fun _ => Or.inl rfl)
    apply Variation.translated_flat r p
    simpa using d
  intro v h
  exact Variation.translated_dyadic r v (fun n i => (h n i).kind)
    (fun n => u _ (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) _ (h n))

theorem translations (s : ∀ i, SlotEstimate r Q i (rate i)) (q : SourceEstimate r Q) :
    ∃ B : ℝ, 0 ≤ B ∧ Translations r rate B := by
  obtain ⟨C,c,u⟩ := uniform_variation r s q
  exact ⟨_,mul_nonneg (mul_nonneg Variation.factor_pos.le Variation.slope_pos.le) c,
    translations_of_bound r u⟩

def collisionWeights (rate : Fin 6 → ℝ) (n : ℕ) (i : Fin 6) : ℝ → ℝ :=
  if 0 < rate i then w (Variation.dyadicScale n) else fun _ => 1

theorem Translations.active {r : Realization T e M P D Z L d par angle H l r₀}
    (h : Translations r rate B) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, ∀ s : Y, ‖s‖ ≤ Variation.dyadicScale n →
      Variation.translated r (collisionWeights rate n) t s ≤
        B * (1+log (1/Variation.dyadicScale n)) * ‖s‖ := by
  apply h.dyadic
  intro n i
  unfold collisionWeights
  split
  · exact Or.inr ⟨by assumption,rfl⟩
  exact Or.inl rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
