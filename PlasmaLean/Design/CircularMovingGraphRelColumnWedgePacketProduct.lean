/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketBaseBound

/-! # Uniform bounds for the momentum gradient at each smoothing scale -/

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
variable {a : ℝ} {V : Fin 6 → ℝ → ℝ}

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

theorem product_bound (r : Realization T e M P D Z L d par angle H l r₀)
    (q : 0 < a) (p : 0 < h) (i : Fin 6) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ t x, ‖Variation.productGrad a h (speciesPhase r i t) x‖ ≤ F := by
  have c : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  let g := fun y => ‖fderiv ℝ (rectangle a h) y‖
  have j : Integrable g :=
    (((rectangle_smooth _ _).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((rectangle_compact q p).fderiv ℝ)).norm
  have m : 0 ≤ ∫ y, g y := integral_nonneg fun _ => norm_nonneg _
  refine ⟨r.C * ∫ y, g y,mul_nonneg c m,fun t x => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c m) fun v => ?_
  change ‖fderiv ℝ (sweep _ _) x (0,v)‖ ≤ _
  rw [sweep_deriv (species_local r i t) (rectangle_smooth a h) (rectangle_compact q p)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have z := ((j.comp_sub_left x).const_mul r.C).mul_const ‖v‖
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) z ?_).trans_eq ?_
  · filter_upwards with y
    change ‖speciesPhase r i t y * fderiv ℝ (rectangle a h) (x-y) (0,v)‖ ≤
      r.C*g (x-y)*‖v‖
    rw [norm_mul,mul_assoc]
    have b := (fderiv ℝ (rectangle a h) (x-y)).le_opNorm ((0:ℝ),v)
    rw [Prod.norm_def] at b
    simp only [norm_zero,max_eq_right (norm_nonneg _)] at b
    exact mul_le_mul (species_bound _ _ _ _) b (norm_nonneg _) c
  · rw [integral_mul_const,integral_const_mul,integral_sub_left_eq_self]

theorem weight_pos (w : ∀ i, Variation.Weight ε (V i)) (i : Fin 6) (y : Space) :
    0 ≤ V i ‖y‖ := by
  rcases w i with h|h
  · rw [h]
    exact Compensated.wp _ _
  · rw [h]
    exact zero_le_one

theorem weight_upper (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (i : Fin 6) (y : Space) : ‖V i (‖y‖)‖ ≤ max 1 (ε^2)⁻¹ := by
  rw [Real.norm_of_nonneg (weight_pos w i y)]
  rcases w i with h|h
  · rw [h]
    exact (w_le p y).trans (le_max_right _ _)
  · rw [h]
    exact le_max_left _ _

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
