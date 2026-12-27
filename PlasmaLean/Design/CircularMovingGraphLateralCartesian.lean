/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralPolar

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open WithLp Cone

def split : Space ≃ₗᵢ[ℝ] WithLp 2 (Tangent × ℝ) where
  toFun y := toLp 2 (toLp 2 ![y 0,y 1],y 2)
  invFun q := toLp 2 ![q.fst 0,q.fst 1,q.snd]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv q := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  map_add' x y := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  map_smul' a y := by
    apply (ofLp_bijective 2).injective
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖(toLp 2 ![y 0,y 1] : Tangent)‖^2 + ‖y 2‖^2 = _
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    rfl

def point (x : Space) (q : Tangent × ℝ) := split.symm (toLp 2 q) + x

theorem point_preserve (x) : MeasurePreserving (point x) volume volume :=
  (measurePreserving_add_right volume x).comp
    (split.symm.measurePreserving.comp (WithLp.volume_preserving_toLp Tangent ℝ))

theorem point_rad (x q) : ‖point x q - x‖ = √(‖q.1‖^2+q.2^2) := by
  unfold point
  rw [add_sub_cancel_right,LinearIsometryEquiv.norm_map,← Real.sqrt_sq (norm_nonneg _),
    prod_norm_sq_eq_of_L2]
  change √(‖q.1‖^2 + ‖q.2‖^2) = _
  rw [Real.norm_eq_abs,sq_abs]

def plane (g : ℝ × ℝ → ℝ) (x : Space) (t : ℝ) :=
  (ball x t).indicator fun y => g (t-‖y-x‖,y 2)

theorem slices (x : Space) (t : ℝ) (g : ℝ × ℝ → ℝ)
    (ig : Integrable (plane g x t)) :
    (∫ y in ball x t, g (t-‖y-x‖,y 2)) =
      2*π*∫ w : ℝ, ∫ s in Ioo 0 (t-|w|), (t-s)*g (s,w+x 2) := by
  have i := (point_preserve x).integrable_comp_of_integrable ig
  have h := integral_map (point_preserve x).measurable.aemeasurable
    (f := plane g x t) (by rw [(point_preserve x).map_eq]; exact ig.aestronglyMeasurable)
  rw [(point_preserve x).map_eq] at h
  rw [← integral_indicator measurableSet_ball]
  refine Eq.trans h ?_
  change (∫ q, (plane g x t ∘ point x) q ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ i,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  refine Eq.trans ?_ (polar w t (fun s => g (s,w+x 2)))
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_apply,plane,indicator,mem_ball,dist_eq_norm,point_rad]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
