/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularEllipseRadius
public import PlasmaLean.Design.CircularUniformTurn

/-! # Exact reconstruction from the local elliptic phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Control

private theorem phase_components {u v : ℝ} (hu : 0 < u) :
    √(u^2+v^2) * cos (arctan (v/u)) = u ∧
    √(u^2+v^2) * sin (arctan (v/u)) = v := by
  have h : √(u^2+v^2) = u * √(1+(v/u)^2) := by
    rw [show u^2+v^2 = u^2*(1+(v/u)^2) by field_simp,
      sqrt_mul (sq_nonneg _),sqrt_sq hu.le]
  rw [h,cos_arctan,sin_arctan]
  have hne : 0 < √(1+(v/u)^2) := by positivity
  constructor <;> field_simp

/-- In the positive dot-product half-plane the measured phase is on the
correct branch and, together with energy, recovers the image exactly. -/
theorem polar_angle {A B r α : ℝ} (hA : 0 < A) (hB : 0 < B) (hab : A*B=2) (hr : 0 < r)
    (y : Plane) (hd : 0 < ellipseDot A B (r • ellipse A B α) y) :
    0 < energy A B y ∧ y = Real.sqrt (energy A B y) •
      ellipse A B (α + angle A B (r • ellipse A B α) y) := by
  let x := y.1/A
  let w := y.2/B
  let u := cos α*x - sin α*w
  let v := -sin α*x - cos α*w
  have dot : ellipseDot A B (r • ellipse A B α) y = r*A*B*u := by
    simp only [ellipseDot,ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      u,x,w]
    field_simp
    ring
  rw [dot] at hd
  have hu : 0 < u := pos_of_mul_pos_right hd (by positivity)
  have ang : angle A B (r • ellipse A B α) y = arctan (v/u) := by
    rw [angle,dot]
    congr 1
    simp only [ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,v,x,w]
    field_simp
  have en : energy A B y = u^2+v^2 := by
    calc
      _ = (A*B)/2*(x^2+w^2) := by unfold energy ellipseDot x w; field_simp
      _ = _ := by
        rw [hab,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul]
        unfold u v
        linear_combination -(x^2+w^2)*sin_sq_add_cos_sq α
  rw [en,ang]
  refine ⟨by positivity,?_⟩
  obtain ⟨hc,hs⟩ := phase_components (v := v) hu
  ext <;> simp only [ellipse,ellipseX,ellipseY,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    sin_add,cos_add]
  · have eq : cos α*u - sin α*v = x := by
      unfold u v
      linear_combination x*sin_sq_add_cos_sq α
    rw [show y.1 = A*(cos α*u - sin α*v) by rw [eq]; unfold x; field_simp]
    linear_combination -A*cos α*hc + A*sin α*hs
  · have eq : -sin α*u - cos α*v = w := by
      unfold u v
      linear_combination w*sin_sq_add_cos_sq α
    rw [show y.2 = B*(-sin α*u - cos α*v) by rw [eq]; unfold w; field_simp]
    linear_combination B*sin α*hc + B*cos α*hs

end PlasmaLean.Circular.Construction.Flow
