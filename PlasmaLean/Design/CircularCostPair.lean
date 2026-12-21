/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCornerGraphs

/-! # Second differences of smooth periodic costs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


theorem metric_second (ca : ContDiff ℝ 2 A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t)) :
    ∃ H : ℝ, 0 < H ∧ ∀ q v, ‖(A (q+v)-A q)-(A q-A (q-v))‖ ≤ H*‖v‖^2 := by
  have shift (a : ℝ × ℝ) (h : ∀ q, A (q+a) = A q) (q : ℝ × ℝ) :
      fderiv ℝ A (q+a) = fderiv ℝ A q := by
    rw [← fderiv_comp_add_right,funext h]
  obtain ⟨H,ph,_,lip⟩ := periodic_diff_bounds
    (ca.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2))
    (fun x t => by simpa using shift (2*π,0) (by rintro ⟨a,b⟩; simp [px]) (x,t))
    (fun x t => by simpa using shift (0,2*π) (by rintro ⟨a,b⟩; simp [pt]) (x,t))
  refine ⟨H,ph,?_⟩
  intro q v
  let f := fun x => A (x+v)-A x
  have da := ca.differentiable (by norm_num)
  have d (x) : DifferentiableAt ℝ (fun y => A (y+v)) x :=
    (differentiableAt_comp_add_right v).mpr (da _)
  have bd (x) : ‖fderiv ℝ f x‖ ≤ H*‖v‖ := by
    unfold f
    rw [fderiv_fun_sub (d x) (da x),fderiv_comp_add_right]
    simpa using lip (x+v) x
  have e := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (f := f)
    (fun x _ => (d x).sub (da x)) (fun x _ => bd x) (mem_univ (q-v)) (mem_univ q)
  simpa [f,sq,mul_assoc] using e

private theorem norm_pair {X Y U : Space} {a b c : ℝ} (cp : 0 < c) (lo : c ≤ ‖U‖)
    (dx : ‖X-U‖ ≤ a) (dy : ‖Y-U‖ ≤ a) (sum : ‖(X-U)+(Y-U)‖ ≤ b) :
    ‖X‖+‖Y‖ ≤ 2*‖U‖+b+a^2/c := by
  have x := pow_le_pow_left₀ (norm_nonneg _) dx 2
  have y := pow_le_pow_left₀ (norm_nonneg _) dy 2
  rw [norm_sub_sq_real] at x y
  have z := (real_inner_le_norm ((X-U)+(Y-U)) U).trans
    (mul_le_mul_of_nonneg_right sum (norm_nonneg _))
  rw [inner_add_left,inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq] at z
  have pos := cp.trans_le lo
  rw [← sub_le_iff_le_add']
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg a) cp lo)
  rw [le_div_iff₀ pos]
  nlinarith [sq_nonneg (‖X‖-‖U‖),sq_nonneg (‖Y‖-‖U‖)]

theorem cost_pair {H : ℝ}
    (cp : 0 < c) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖) (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖)
    (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (sec : ∀ q v, ‖(A (q+v)-A q)-(A q-A (q-v))‖ ≤ H*‖v‖^2)
    (q v d : ℝ × ℝ) (nd : ‖d‖ = 1) :
    ‖A (q+v) (d+v)‖+‖A (q-v) (d-v)‖ ≤ 2*‖A q d‖+(H+2*C+4*C^2/c)*‖v‖^2 := by
  have dif (w : ℝ × ℝ) : ‖A (q+w) (d+w)-A q d‖ ≤ 2*C*‖w‖ := by
    have b := ((A (q+w)-A q).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (lip _ _) (norm_nonneg _))
    rw [nd,mul_one,sub_apply,add_sub_cancel_left] at b
    rw [map_add,add_sub_right_comm]
    linarith [norm_add_le (A (q+w) d-A q d) (A (q+w) w),hi (q+w) w]
  have sum : ‖(A (q+v) (d+v)-A q d)+(A (q-v) (d-v)-A q d)‖ ≤ (H+2*C)*‖v‖^2 := by
    have a := ((A (q+v)-A q-(A q-A (q-v))).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (sec q v) (norm_nonneg _))
    rw [nd,mul_one] at a
    have b := ((A (q+v)-A (q-v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (lip _ _) (norm_nonneg _))
    rw [show q+v-(q-v)=v+v by abel] at b
    have k := (norm_add_le _ _).trans (add_le_add a b)
    simp only [sub_apply] at k
    rw [map_add,map_sub,show A (q+v) d+A (q+v) v-A q d+(A (q-v) d-A (q-v) v-A q d) =
      A (q+v) d-A q d-(A q d-A (q-v) d)+(A (q+v) v-A (q-v) v) by abel]
    have nn := (cp.trans_le (by simpa [nd] using (lo q d).trans (hi q d) : c ≤ C)).le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_add_le v v) nn)
      (norm_nonneg v)]
  have b := norm_pair cp (by simpa [nd] using lo q d : c ≤ ‖A q d‖) (dif v)
    (by simpa [sub_eq_add_neg] using dif (-v) : ‖A (q-v) (d-v)-A q d‖ ≤ 2*C*‖v‖) sum
  convert b using 1
  ring

end PlasmaLean.Circular.Construction.Flow
