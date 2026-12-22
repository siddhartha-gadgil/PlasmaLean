/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPencil

/-! # Interpolation of the balanced first pressure jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric


def pencilField (u : ℝ) (F G H : Angles → Angles → ℂ) (z : ℂ) (v p : Angles) :=
  pencil u (F v p) (G v p) (H v p) z

variable {F G H : Angles → Angles → ℂ} {p : Angles}

theorem pencilField_diff (u : ℝ) (z : ℂ) (v : Angles)
    (df : DifferentiableAt ℂ (F v) p) (dg : DifferentiableAt ℂ (G v) p)
    (dh : DifferentiableAt ℂ (H v) p) : DifferentiableAt ℂ (pencilField u F G H z v) p := by
  unfold pencilField pencil
  fun_prop

theorem pencilField_deriv (u : ℝ) (z : ℂ) (v : Angles)
    (df : DifferentiableAt ℂ (F v) p) (dg : DifferentiableAt ℂ (G v) p)
    (dh : DifferentiableAt ℂ (H v) p) (w : Angles) :
    fderiv ℂ (pencilField u F G H z v) p w =
      pencil u (fderiv ℂ (F v) p w) (fderiv ℂ (G v) p w) (fderiv ℂ (H v) p w) z := by
  have line : HasDerivAt (fun t : ℂ => p + t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add p)
  have along {f : Angles → ℂ} (d : DifferentiableAt ℂ f p) :
      HasDerivAt (fun t : ℂ => f (p+t • w)) (fderiv ℂ f p w) 0 := by
    have h := d.hasFDerivAt
    have a : HasFDerivAt f (fderiv ℂ f p) (p+(0:ℂ) • w) := by simpa
    exact a.comp_hasDerivAt (0:ℂ) (f := fun t : ℂ => p + t • w) line
  have slope := ((along dg).sub (along df)).div_const (u:ℂ)
  exact (along (pencilField_diff u z v df dg dh)).unique
    (((along df).add (slope.const_mul (z-1))).add
      (((along dh).sub ((along df).sub slope)).const_mul ((1-z)*(1-z/(1+u)))))

theorem pencil_seed {Hy Hx H₀ Vy Vx V₀ : Angles → Angles → ℂ} {Q₀ : Angular}
    {x y D A B J : ℝ} (lt : y < x) (pd : 0 < D) (v : Angles)
    (h₀ : H₀ v (v.1,0) = 0) (v₀ : V₀ v (v.1,0) = (y:ℂ)-D)
    (q₀ : fderiv ℂ (V₀ v) (v.1,0) (0,1) = Q₀ v)
    (dy : DifferentiableAt ℂ (Vy v) (v.1,0)) (dx : DifferentiableAt ℂ (Vx v) (v.1,0))
    (d₀ : DifferentiableAt ℂ (V₀ v) (v.1,0))
    (hy : ‖Hy v (v.1,0)‖ ≤ A*D^2)
    (hd : ‖Hx v (v.1,0)-Hy v (v.1,0)‖ ≤ (x-y)*(A*D))
    (vy : ‖Vy v (v.1,0)-y‖ ≤ B*D^2)
    (vd : ‖(Vx v (v.1,0)-x)-(Vy v (v.1,0)-y)‖ ≤ (x-y)*(B*D))
    (qy : ‖fderiv ℂ (Vy v) (v.1,0) (0,1)-Q₀ v‖ ≤ J*D)
    (qd : ‖fderiv ℂ (Vx v) (v.1,0) (0,1)-fderiv ℂ (Vy v) (v.1,0) (0,1)‖ ≤ (x-y)*J)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 4) :
    ‖pencilField ((x-y)/D) Hy Hx H₀ z v (v.1,0)‖ ≤ 81*A*D^2 ∧
    ‖pencilField ((x-y)/D) Vy Vx V₀ z v (v.1,0)-((y:ℂ)+(z-1)*D)‖ ≤ 81*B*D^2 ∧
    ‖fderiv ℂ (pencilField ((x-y)/D) Vy Vx V₀ z v) (v.1,0) (0,1)-Q₀ v‖ ≤ 81*J*D := by
  let u := (x-y)/D
  have pu : 0 < u := div_pos (sub_pos.mpr lt) pd
  have scale (C : ℝ) : (x-y)*(C*D) = u*(C*D^2) := by unfold u; field_simp
  rw [scale] at hd vd
  rw [show (x-y)*J = u*(J*D) by unfold u; field_simp] at qd
  rw [mul_assoc 81,mul_assoc 81,mul_assoc 81]
  refine ⟨?_,?_,?_⟩
  · unfold pencilField
    exact pencil_bound pu hy hd (by rw [h₀,norm_zero]; exact (norm_nonneg _).trans hy) hz
  · have xu : (y:ℂ)+u*D = x := by
      rw [← Complex.ofReal_mul,← Complex.ofReal_add]
      congr 1
      unfold u
      rw [div_mul_cancel₀ _ pd.ne']
      ring
    unfold pencilField
    rw [pencil_affine pu,xu,v₀,sub_self]
    exact pencil_bound pu vy vd (by rw [norm_zero]; exact (norm_nonneg _).trans vy) hz
  · rw [pencilField_deriv u z v dy dx d₀,q₀]
    have e := pencil_affine pu (fderiv ℂ (Vy v) (v.1,0) (0,1))
      (fderiv ℂ (Vx v) (v.1,0) (0,1)) (Q₀ v) (Q₀ v) 0 z
    simp only [mul_zero,add_zero,sub_zero,sub_self] at e
    rw [e]
    exact pencil_bound pu qy (by rw [sub_sub_sub_cancel_right]; exact qd)
      (by rw [norm_zero]; exact (norm_nonneg _).trans qy) hz

end PlasmaLean.Circular.CoilControl.Newton
