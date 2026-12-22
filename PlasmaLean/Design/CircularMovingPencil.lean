/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareSmall

/-! # Balanced holomorphic interpolation of two nearby Hamiltonians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric

/-- Values at 1 and 1+u are prescribed by a and b. The third value c enforces
the balance condition at 0. The scale u is the separation divided by the window size. -/
def pencil (u : ℝ) (a b c z : ℂ) : ℂ :=
  a + (z-1)*((b-a)/u) + (1-z)*(1-z/(1+u))*(c-(a-(b-a)/u))

@[simp] theorem pencil_zero (u : ℝ) (a b c : ℂ) : pencil u a b c 0 = c := by
  simp only [pencil,zero_sub,zero_div,sub_zero,one_mul]
  ring

@[simp] theorem pencil_one (u : ℝ) (a b c : ℂ) : pencil u a b c 1 = a := by
  simp [pencil]

theorem pencil_next {u : ℝ} (hu : 0 < u) (a b c : ℂ) :
    pencil u a b c (1+u) = b := by
  have n : (1:ℂ)+u ≠ 0 := by exact_mod_cast (show (1:ℝ)+u ≠ 0 by positivity)
  have p : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [pencil,div_self n,sub_self,mul_zero,zero_mul,add_zero,add_sub_cancel_left,
    mul_div_cancel₀ _ p]
  ring

theorem pencil_hol (u : ℝ) (a b c : ℂ) : Differentiable ℂ (pencil u a b c) := by
  unfold pencil
  fun_prop

theorem pencil_real (u a b c x : ℝ) : (pencil u a b c x).im = 0 := by
  unfold pencil
  norm_cast

theorem pencil_affine {u : ℝ} (hu : 0 < u) (a b c x y z : ℂ) :
    pencil u a b c z - (x+(z-1)*y) =
      pencil u (a-x) (b-(x+u*y)) (c-(x-y)) z := by
  have p : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have eq : (b-(x+u*y)-(a-x))/u = (b-a)/u-y := by field_simp; ring
  unfold pencil
  rw [eq]
  ring

theorem pencil_estimate {u : ℝ} (hu : 0 < u) {a b c z : ℂ} {A B C : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b-a‖ ≤ u*B) (hc : ‖c-(a-(b-a)/u)‖ ≤ C)
    (hz : z ∈ ball (0:ℂ) 4) : ‖pencil u a b c z‖ ≤ A + 5*B + 25*C := by
  have nz := (mem_ball_zero_iff.mp hz).le
  have p : ‖(b-a)/u‖ ≤ B := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ hu,mul_comm]
    exact hb
  have d : ‖z-1‖ ≤ 5 := by exact (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
  have e : ‖1-z/(1+u)‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_div,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith [div_le_self (norm_nonneg z) (by linarith : (1:ℝ) ≤ 1+u)]
  unfold pencil
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add ha (mul_le_mul d p (norm_nonneg _) (by norm_num))
  rw [norm_mul,norm_mul,norm_sub_rev (1:ℂ) z]
  exact mul_le_mul (by nlinarith [mul_le_mul d e (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 5)])
    hc (norm_nonneg _) (by norm_num)

theorem pencil_bound {u : ℝ} (hu : 0 < u) {a b c z : ℂ} {E : ℝ}
    (ha : ‖a‖ ≤ E) (hb : ‖b-a‖ ≤ u*E) (hc : ‖c‖ ≤ E)
    (hz : z ∈ ball (0:ℂ) 4) : ‖pencil u a b c z‖ ≤ 81*E := by
  have p : ‖(b-a)/u‖ ≤ E := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ hu,mul_comm]
    exact hb
  have h : ‖c-(a-(b-a)/u)‖ ≤ 3*E := by
    linarith [norm_sub_le c (a-(b-a)/u),norm_sub_le a ((b-a)/u)]
  exact (pencil_estimate hu ha hb h hz).trans_eq (by ring)

theorem pencil_compare {D d C : ℝ} (p : 0 < D) (pd : 0 < d) (le : d ≤ D)
    {f : ℂ → ℂ} {x y : ℂ} (hol : DifferentiableOn ℂ f (ball 0 4))
    (bd : ∀ z ∈ ball (0:ℂ) 4, ‖f z - (x+(z-1)*y)‖ ≤ C*D^2) :
    ‖f (1+((d/D:ℝ):ℂ)) - f 1 - ((d/D:ℝ):ℂ)*y‖ ≤ C*D*d := by
  let g := fun z : ℂ => f (1+z) - (x+z*y)
  have mem (z : ℂ) (hz : z ∈ ball (0:ℂ) 3) : 1+z ∈ ball (0:ℂ) 4 :=
    mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hz]))
  have ag : DifferentiableOn ℂ g (ball 0 3) := by
    intro z hz
    exact (((hol.differentiableAt (isOpen_ball.mem_nhds (mem z hz))).comp z
      (differentiableAt_id.const_add 1)).sub
        ((differentiableAt_id.mul_const y).const_add x)).differentiableWithinAt
  have bg (z) (hz : z ∈ ball (0:ℂ) 3) : ‖g z‖ ≤ C*D^2 := by
    simpa [g] using bd _ (mem z hz)
  have hu : ‖((d/D:ℝ):ℂ)‖ = d/D := by simp [Real.norm_eq_abs,abs_of_pos pd,abs_of_pos p]
  have small : ‖((d/D:ℝ):ℂ)‖ < 3/2 := by rw [hu]; linarith [(div_le_one p).mpr le]
  have h := small_disc (by norm_num : (0:ℝ) < 3) ag bg small
  rw [hu,show g ((d/D:ℝ):ℂ) - g 0 =
    f (1+((d/D:ℝ):ℂ)) - f 1 - ((d/D:ℝ):ℂ)*y by simp only [g,add_zero]; ring] at h
  have nn := (norm_nonneg _).trans h
  rw [show 2*(C*D^2)/3*(d/D) = 2/3*(C*D*d) by field_simp] at h nn
  linarith

end PlasmaLean.Circular.CoilControl.Newton
