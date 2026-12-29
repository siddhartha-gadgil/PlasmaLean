/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyData

/-! # Spatial derivatives of smooth profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f g : Space → ℝ} (a : Fin 3) (w : List (Fin 3))

def dx (a : Fin 3) (f : Space → ℝ) : Space → ℝ :=
  fun x => fderiv ℝ f x (coordVec a)

@[simp] theorem empty (f : Space → ℝ) : D [] f = f := rfl

theorem cons (f : Space → ℝ) : D (a :: w) f = dx a (D w f) := rfl

theorem append (w v : List (Fin 3)) (f : Space → ℝ) :
    D (w ++ v) f = D w (D v f) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,cons,ih,cons]

theorem last (f : Space → ℝ) : D (w ++ [a]) f = D w (dx a f) := append ..

theorem smooth_dx (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx a f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_D (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D w f) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact smooth_dx b ih

theorem dx_mul (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) :
    dx a (f*g) = dx a f * g + f * dx a g := by
  funext x
  have e := fderiv_mul (h.differentiable (by simp) x) (k.differentiable (by simp) x)
  simp only [dx,e,Pi.add_apply,Pi.mul_apply]
  change f x * (fderiv ℝ g x) (coordVec a) + g x * (fderiv ℝ f x) (coordVec a) = _
  ring

theorem D_add (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) :
    D w (f+g) = D w f + D w g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [D,ih]
    rw [fderiv_add ((smooth_D w h).differentiable (by simp) x)
      ((smooth_D w k).differentiable (by simp) x)]
    rfl

theorem D_scale (h : ContDiff ℝ ∞ f) (c : ℝ) :
    D w (fun y => c * f y) = fun x => c * D w f x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [D,ih]
    rw [fderiv_const_mul ((smooth_D w h).differentiable (by simp) x)]
    rfl

theorem D_sum {κ : Type*} {u : κ → Space → ℝ} {S : Finset κ}
    (h : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) :
    D w (fun y => ∑ i ∈ S, u i y) = fun x => ∑ i ∈ S, D w (u i) x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [D,ih]
    rw [fderiv_fun_sum (fun i hi => (smooth_D w (h i hi)).differentiable (by simp) x)]
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ (coordVec a))
      (fun i => fderiv ℝ (D w (u i)) x) S


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
