/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJointConstruction

/-! # A moving point inside a winding family of sections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Contract Forms Fields
variable {p : Poly}


/-- The winding about a moving point cannot change along a path avoiding
the moving curve. At every time the curve therefore meets the outward
ray from that point, and the radius of the point is smaller. -/
theorem moving_winding {f : ℝ × ℝ → ℂ} {w : ℝ → ℂ} {θ : ℝ → ℝ}
    (cf : Continuous f) (cw : Continuous w) (init : w 0 = 0)
    (per : ∀ x t, f (x+2*π,t) = f (x,t)) (avoid : ∀ x t, f (x,t) ≠ w t)
    (ct : Continuous θ) (wind : ∀ x, θ (x+2*π) = θ x+2*π)
    (polar : ∀ x, ∃ r : ℝ, 0 < r ∧ f (x,0) = (r:ℂ)*Complex.exp (θ x*Complex.I))
    (t : ℝ) : ∃ x, ‖w t‖ < ‖f (x,t)‖ := by
  let g : ℝ × ℝ → ℂ := fun q => f q - w q.2
  have ne (q) : g q ≠ 0 := sub_ne_zero.mpr (avoid q.1 q.2)
  obtain ⟨A,ca,pa⟩ := exists_angle_lift (g := g) (cf.sub (cw.comp continuous_snd)) ne
  obtain ⟨n,shift⟩ := exists_int_shift ca ne pa (2*π,0)
    (by rintro ⟨x,y⟩; simp [g,per])
  have int (q : ℝ × ℝ) : ∃ k : ℤ, (A (q.1,0)-θ q.1)/(2*π) = k := by
    obtain ⟨r,hr,e⟩ := polar q.1
    have v : g (q.1,0) = (r:ℂ)*Complex.exp (θ q.1*Complex.I) := by simpa [g,init] using e
    have nr : ‖g (q.1,0)‖ = r := by
      rw [v,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hr,mul_one]
    obtain ⟨k,hk⟩ := exists_int_of_polar_eq (a := θ q.1) (ne (q.1,0))
      (by rw [nr]; exact v) (pa (q.1,0)) rfl
    exact ⟨k,by rw [hk,add_sub_cancel_left,mul_div_cancel_right₀ _ two_pi_pos.ne']⟩
  have e := const_of_int_valued (F := fun q => (A (q.1,0)-θ q.1)/(2*π))
    (by fun_prop) int (2*π,0) (0,0)
  have eq := (div_left_inj₀ two_pi_pos.ne').mp e
  have s := shift (0,0)
  have u := wind 0
  change A (0+2*π,0+0) = _ at s
  simp only [zero_add] at s u eq
  have wn : (n:ℝ)*(2*π) = 2*π := by linarith
  have adv (x : ℝ) : A (x+2*π,t) = A (x,t)+2*π := by simpa [wn] using shift (x,t)
  obtain ⟨x,hx⟩ := degree_one (g := fun x => A (x,t)) two_pi_pos (by fun_prop) adv (Complex.arg (w t))
  refine ⟨x,?_⟩
  have eqf : f (x,t) = ((‖g (x,t)‖+‖w t‖ : ℝ) : ℂ) *
      Complex.exp (Complex.arg (w t)*Complex.I) := by
    rw [Complex.ofReal_add,add_mul,Complex.norm_mul_exp_arg_mul_I,← hx,← pa]
    exact (sub_add_cancel _ _).symm
  rw [eqf,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact lt_add_of_pos_left _ (norm_pos_iff.mpr (ne (x,t)))

end PlasmaLean.Circular.Construction.Flow.PhaseData
