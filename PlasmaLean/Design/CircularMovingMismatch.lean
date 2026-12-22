/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDomain

/-! # Detecting angular mismatch through a uniform momentum gap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set

variable {H V : Ham} {m M x y b E d : ℝ}

theorem Domain.speed_lower (U : Domain H V m M) (pm : 0 < m)
    {z : ℝ × ℝ} {u v : ℝ} (hu : (z,u) ∈ U.S) (hv : (z,v) ∈ U.S) :
    m * |v-u| ≤ |V z v - V z u| := by
  have aux (a b : ℝ) (ha : (z,a) ∈ U.S) (hb : (z,b) ∈ U.S) (lt : a < b) :
      m * |b-a| ≤ |V z b - V z a| := by
    have inside (p) (hp : p ∈ Icc a b) : (z,p) ∈ U.S :=
      U.segment z a b ha hb p (by rwa [uIcc_of_le lt.le])
    have dv : DifferentiableOn ℝ (V z) (Icc a b) := by
      intro p hp
      obtain ⟨_,h,_⟩ := U.curv z p (inside p hp)
      exact h.differentiableAt.differentiableWithinAt
    obtain ⟨p,hp,e⟩ := exists_deriv_eq_slope (V z) lt dv.continuousOn (dv.mono Ioo_subset_Icc_self)
    obtain ⟨d,hd,md,_⟩ := U.curv z p (inside p (Ioo_subset_Icc_self hp))
    rw [← (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e,hd.deriv,abs_mul,abs_of_pos (pm.trans_le md)]
    exact mul_le_mul_of_nonneg_right md (abs_nonneg _)
  rcases lt_trichotomy u v with lt|rfl|gt
  · exact aux u v hu hv lt
  · simp
  · rw [abs_sub_comm,abs_sub_comm (V z v)]
    exact aux v u hv hu gt

theorem moving_mismatch (g : TiltGraph H V (1/2) 2 y b) (U : Domain H V m M)
    (pm : 0 < m) (zero : ∀ z, (z,0) ∈ U.S) (inside : ∀ z, (z,g.mom z) ∈ U.S)
    (near : ∀ z, |V z 0-x| ≤ E) (small : E < m*d) (gap : ∀ z, d ≤ |g.mom z|) :
    ∀ z, fderiv ℝ g.A z (x,1) ≠ y := by
  intro z eq
  rw [show (x,(1:ℝ)) = (0,1) + x • ((1,0) : ℝ × ℝ) by simp,
    map_add,map_smul,smul_eq_mul] at eq
  have nz : 0 < fderiv ℝ g.A z (1,0) := lt_of_lt_of_le (by norm_num) (g.bound z).1
  have vel : V z (g.mom z) = x := by
    apply mul_right_cancel₀ nz.ne'
    exact add_left_cancel ((g.flow z).trans eq.symm)
  have bd := U.speed_lower pm (inside z) (zero z)
  rw [zero_sub,abs_neg,vel] at bd
  exact small.not_ge ((mul_le_mul_of_nonneg_left (gap z) pm.le).trans (bd.trans (near z)))

end PlasmaLean.Circular.CoilControl.Newton
