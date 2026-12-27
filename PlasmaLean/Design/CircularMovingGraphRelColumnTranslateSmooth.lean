/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateRegular

/-! # Strong convergence of the regular drift contribution -/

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

theorem driven_increment {k : ℝ≥0} (h : LipschitzWith k r.Y) (z : ℝ × Y) (u : Y) :
    ‖r.Y (z.1,z.2.1) - r.Y (z.1,z.2.1-u.1)‖ ≤ k*‖u‖ := by
  rw [← dist_eq_norm]
  refine (h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ k.coe_nonneg)
  rw [Prod.dist_eq,dist_self,dist_eq_norm,sub_sub_cancel]
  exact max_le (norm_nonneg _) (norm_fst_le _)

theorem remainder_bound (i : Fin 6) (k : IsCompact K) (t : ∀ z ∈ K, z.1 ∈ Icc 0 T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ u : Y, ‖u‖ ≤ 1 → ‖remainder r i z u‖ ≤ C * ‖u‖ := by
  obtain ⟨A,p,j⟩ := speed_increment k i
  obtain ⟨w,l⟩ := r.solution.lipschitz
  let B := D+drivenEnvelope e M P D T par
  let G := ‖charges e i‖ * ((w:ℝ) + A*B + w)
  refine ⟨max A G,le_max_of_le_left p,?_⟩
  intro z hz u hu
  have a := j z hz u hu
  have h := driven_increment r l z u
  have b : ‖signalB r (z.1,z.2.1)‖ ≤ B := (signal_bound r _ (t _ hz) z.2.1).2
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _)]
  apply max_le_max
  · have c := (PiLp.norm_apply_le _ 2).trans a
    simpa only [remainder,along,lineField,velocityField,shift,Prod.fst_sub,
      Prod.snd_sub,sub_zero,PiLp.sub_apply] using c
  rw [remainder_snd]
  dsimp only
  rw [norm_smul]
  unfold G
  rw [mul_assoc,add_mul,add_mul,mul_right_comm A B]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) (norm_nonneg _)
  · exact (norm_fst_le _).trans h
  · exact (norm_cross_le _ _).trans (mul_le_mul a b (norm_nonneg _) (by positivity))
  exact (norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (Average.V_bound (masses_pos i) _)).trans ((norm_snd_le _).trans h))

theorem regular (i : Fin 6) (k : IsCompact K) (t : ∀ z ∈ K, z.1 ∈ Icc 0 T)
    {I : Set ℝ} {N a : ℝ} (m : MeasurableSet I) (u : ∀ z ∈ K, z.1 ∈ I)
    (mf : Measurable F)
    (b : ∀ᵐ z ∂(volume.restrict I).prod (volume : Measure Y), |F z| ≤ N)
    (pa : 0 < a) (ha : a ≤ 1) :
    Vanishes K 1 (correction a (remainder r i) F) := by
  obtain ⟨G,mg,eq,h⟩ := time_collar m mf b
  obtain ⟨C,pc,j⟩ := remainder_bound r i k t
  have l : ∀ᵐ z ∂volume.restrict K, ∀ᵐ v, ‖v‖ ≤ 1 → ‖remainder r i z v‖ ≤ C * ‖v‖ := by
    filter_upwards [ae_restrict_mem k.measurableSet] with z hz
    exact ae_of_all _ (j z hz)
  apply (derivative (Or.inl rfl) k.measurableSet mg one_pos (h K k 1 1) pa ha
    (remainder_meas r i) pc l).congr
  filter_upwards with δ
  filter_upwards [ae_restrict_mem k.measurableSet] with z hz
  filter_upwards with v
  rw [correction,correction,eq z (u _ hz),eq (shift z v) (u z hz)]

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
