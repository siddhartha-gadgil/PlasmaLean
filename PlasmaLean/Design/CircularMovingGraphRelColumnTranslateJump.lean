/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateFree

/-! # Spacetime cost of the incoming step at a fixed aspect ratio -/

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

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem shift_bound {I : Set ℝ} {N : ℝ} (t : ∀ z ∈ K, z.1 ∈ I)
    (b : ∀ᵐ z ∂(volume.restrict I).prod (volume : Measure Y), |F z| ≤ N) :
    ∀ᵐ z ∂volume.restrict K, ∀ᵐ u, |F (shift z u) - F z| ≤ N+N := by
  have c : volume.restrict K ≤ (volume.restrict I).prod (volume : Measure Y) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Y)),Measure.prod_restrict]
    have j : K ⊆ I ×ˢ (univ : Set Y) := fun z h => ⟨t z h,mem_univ _⟩
    exact Measure.restrict_mono j le_rfl
  refine Filter.Eventually.filter_mono (ae_mono c) ?_
  have h := Measure.ae_ae_of_ae_prod b
  have l : ∀ᵐ z ∂(volume.restrict I).prod (volume : Measure Y), ∀ᵐ y, |F (z.1,y)| ≤ N :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [b,l] with z f g
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure Y) z.2).quasiMeasurePreserving.ae g]
    with u l
  exact (abs_sub _ _).trans (add_le_add l f)

variable (r : Realization T e M P D Z L d par angle H l r₀)

include r

theorem physical_jump_meas (i : Fin 6) :
    Measurable (Function.uncurry (jump e H i)) := by
  have m := r.solution.lipschitz.choose_spec.continuous.measurable
  have u := signal_meas r
  apply jump_meas
  · simpa only [signalE,Pi.sub_def,add_sub_cancel_right] using u.1.sub m.fst
  simpa only [signalB,Pi.sub_def,add_sub_cancel_right] using u.2.sub m.snd

/-- No regularity of the input density is required at either moving front. -/
theorem jump_estimate (k : IsCompact K) (i : Fin 6)
    {I : Set ℝ} {N : ℝ} (t : ∀ z ∈ K, z.1 ∈ I)
    (mf : Measurable F) (pn : 0 ≤ N)
    (b : ∀ᵐ z ∂(volume.restrict I).prod (volume : Measure Y), |F z| ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a δ : ℝ, 0 < a → 0 < δ →
      let A := correction a (fun z u => (0,jump e H i z u)) F δ
      (∀ᵐ z ∂volume.restrict K, Integrable (A z)) ∧
        IntegrableOn (fun z => |∫ u, A z u|) K ∧
        (∫ z in K, |∫ u, A z u|) ≤ C*a := by
  let W := 2 * (‖charges e i‖ * (D+D))
  have p : 0 ≤ D := (norm_nonneg _).trans (r.bd 0)
  have w : 0 ≤ W := by unfold W; positivity
  obtain ⟨C,c,j⟩ := step_bound k (mul_nonneg w (add_nonneg pn pn))
  refine ⟨C,c,?_⟩
  intro a δ pa pd
  have g : Measurable (Function.uncurry (fun z u => F (shift z u) - F z)) :=
    (mf.comp shift_cont.measurable).sub (mf.comp measurable_fst)
  refine j a δ pa pd (jump e H i) _ (physical_jump_meas r i) g ?_
  obtain ⟨A,B,h⟩ := r.step
  filter_upwards [shift_bound t b] with z hz
  filter_upwards [hz] with u hu m _
  rw [mul_right_comm W]
  exact mul_le_mul (jump_bound h r.bd e i z u m) hu (abs_nonneg _)
    ((norm_nonneg _).trans (jump_bound h r.bd e i z u m))

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
