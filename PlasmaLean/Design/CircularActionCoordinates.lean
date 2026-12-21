/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformTurn

/-! # Action and angle coordinates for the invariant ellipse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Set Control

/-- The magnetic normalization fixes the product of the ellipse axes. -/
theorem axes_product {A B : ℝ} (_hA : 0 < A) (_hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (hd : A^2-B^2=4*(5/2)/omega) : A*B=2 := by
  have hw := irrational_omega.ne_zero
  field_simp at ha hb hd
  apply mul_right_cancel₀ (show (5:ℝ) ≠ 0 by norm_num)
  nlinarith [congrArg (fun x : ℝ => x*A) ha,congrArg (fun x : ℝ => x*B) hb]

/-- Clockwise angle followed by the nonnegative quadratic action. -/
def polarPoint (A B : ℝ) (x : Plane) := Real.sqrt x.2 • ellipse A B x.1

theorem polar_energy {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hab : A*B=2)
    (x : Plane) (hx : 0 < x.2) : energy A B (polarPoint A B x) = x.2 := by
  have h : ellipseDot A B (ellipse A B x.1) (ellipse A B x.1) = 2 := by
    simp only [ellipseDot,ellipse,ellipseX,ellipseY]
    conv_rhs => rw [← hab]
    field_simp
    rw [add_comm,sin_sq_add_cos_sq]
  unfold energy polarPoint
  rw [show ellipseDot A B (√x.2 • ellipse A B x.1) (√x.2 • ellipse A B x.1) =
      (√x.2)^2 * ellipseDot A B (ellipse A B x.1) (ellipse A B x.1) by
        simp only [ellipseDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring, sq_sqrt hx.le,h]
  ring

theorem polar_period (A B : ℝ) (x : Plane) :
    polarPoint A B (x.1+2*π,x.2) = polarPoint A B x := by
  simp [polarPoint,ellipse,ellipseX,ellipseY]

theorem polar_smooth (A B : ℝ) (x : Plane) (hx : 0 < x.2) (n : ℕ) :
    ContDiffAt ℝ n (polarPoint A B) x := by
  unfold polarPoint ellipse ellipseX ellipseY
  fun_prop (disch := exact hx.ne')

theorem polar_range (A B : ℝ) (α I : ℝ) :
    ∃ β ∈ Set.Icc 0 (2*π), polarPoint A B (α,I) = polarPoint A B (β,I) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) α 0
  rw [zero_add] at hm
  have per : Function.Periodic (fun t => polarPoint A B (t,I)) (2*π) :=
    fun t => polar_period A B (t,I)
  exact ⟨_,Ico_subset_Icc_self hm,(per.zsmul m).sub_eq α |>.symm⟩

end PlasmaLean.Circular.Construction.Flow
