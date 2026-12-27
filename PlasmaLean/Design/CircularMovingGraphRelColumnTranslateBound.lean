/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateRecover

/-! # Bounds for smoothed terms and recovery of a static trace -/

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

variable {N a b : ℝ}

/-- Rectangular averaging does not increase an essential supremum. -/
theorem sweep_bound {f : Y → ℝ} (m : ∀ᵐ y, ‖f y‖ ≤ N) (pa : 0 < a) (pb : 0 < b) (x : Y) :
    ‖sweep f (rectangle a b) x‖ ≤ N := by
  have i := ((rectangle_integrable pa pb).comp_sub_left x).const_mul N
  unfold sweep
  refine (norm_integral_le_of_norm_le i ?_).trans_eq ?_
  · filter_upwards [m] with y hy
    rw [norm_mul,Real.norm_of_nonneg (rectangle_nonneg pa pb _)]
    exact mul_le_mul_of_nonneg_right hy (rectangle_nonneg pa pb _)
  rw [integral_const_mul,integral_sub_left_eq_self,rectangle_integral pa pb,mul_one]

theorem phase_bound (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (pa : 0 < a) (pb : 0 < b) (t : ℝ) (x : Y) :
    ‖sweep (speciesPhase r i t) (rectangle a b) x‖ ≤ r.C :=
  sweep_bound (ae_of_all _ (species_bound r i t)) pa pb x

theorem source_bound {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    (m : ∀ i z p, ‖Q i z p‖ ≤ N) (i : Fin 6) (pa : 0 < a) (pb : 0 < b)
    (t : ℝ) (x : Y) :
    ‖sweep (slice (Q i) t) (rectangle a b) x‖ ≤ N :=
  sweep_bound (ae_of_all _ fun y => m i (t,y.1) y.2) pa pb x

theorem source_uniform {g Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    (src : SourceRep T L d par g Q) :
    ∃ N, 0 ≤ N ∧ (∀ i z p, ‖Q i z p‖ ≤ N) ∧
      ∀ i a b, 0 < a → 0 < b → ∀ t x, ‖sweep (slice (Q i) t) (rectangle a b) x‖ ≤ N := by
  obtain ⟨N,c,m⟩ := src.bound
  exact ⟨N,c,m,fun i _ _ pa pb => source_bound m i pa pb⟩

theorem ScalePath.static (s : ScalePath) {f : Y → ℝ} {n : ℕ} {A : Set Y}
    (k : IsCompact A) (hn : n = 1 ∨ n = 2)
    (m : Measurable f) (u : ∀ᵐ y, ‖f y‖ ≤ N) :
    Tendsto (fun j => ∫ y in A, |sweep f (s.k j) y - f y|^n) atTop (𝓝 0) := by
  have v := Measure.quasiMeasurePreserving_snd (μ:=volume.restrict (Ioc 0 (1:ℝ))) |>.ae u
  have t := (s.recover (G:=fun _ => f) k hn (m.comp measurable_snd)
    (T:=1) (N:=N) (by simpa only [Real.norm_eq_abs] using v)).2
  simpa only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,
    one_smul] using t

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
