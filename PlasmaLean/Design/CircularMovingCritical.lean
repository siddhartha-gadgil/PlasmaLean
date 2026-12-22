/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTilt
public import PlasmaLean.Design.CircularTiltCritical

/-! # Elimination of the period difference by a critical point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.TiltGraph

open Real Set

variable {H V G U : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph G U l L η e)
    {Z : ℝ × ℝ → ℝ}

theorem critical_speed :
    ∃ z, η-ω = Y.jac z*(U z (Y.mom z)-V z (X.mom z)) := by
  obtain ⟨z,h⟩ := tilt_critical (F := Y.A-X.A) (b := 0) (c := 0) (Y.ca.sub X.ca) X.ca
    (by intros; simp [X.pa,Y.pa]) (by intros; simp [X.pu,Y.pu]) X.pa X.pu
  have dg := ((Y.ca.differentiable one_ne_zero z).hasFDerivAt.sub
    (X.ca.differentiable one_ne_zero z).hasFDerivAt).fderiv
  rw [dg] at h
  simp only [sub_apply,zero_mul,add_zero,sub_eq_zero] at h
  have f := Y.flow z
  rw [h (0,1),h (1,0)] at f
  refine ⟨z,?_⟩
  unfold jac mom
  rw [h (1,0)]
  linarith [X.flow z]

theorem inverse_column (hl : 0 < l) (cZ : ContDiff ℝ 1 Z)
    (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1) (q : ℝ × ℝ) :
    fderiv ℝ Z q (1,0) = (X.jac (pull Z q))⁻¹ := by
  have eq : X.A ∘ pull Z = Prod.fst := funext ax
  have d := ((X.ca.differentiable one_ne_zero (pull Z q)).hasFDerivAt.comp q
    ((cZ.differentiable one_ne_zero q).hasFDerivAt.prodMk hasFDerivAt_snd)).fderiv
  have dr : fderiv ℝ X.A (pull Z q) (fderiv ℝ Z q (1,0),0) = 1 := by
    change fderiv ℝ (X.A ∘ pull Z) q = _ at d
    rw [eq,hasFDerivAt_fst.fderiv] at d
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0)) d.symm
  rw [show (fderiv ℝ Z q (1,0),(0:ℝ)) = fderiv ℝ Z q (1,0) • ((1,0) : ℝ × ℝ) by simp,
    map_smul,smul_eq_mul] at dr
  unfold jac
  apply mul_right_cancel₀ (hl.trans_le (X.bound (pull Z q)).1).ne'
  rw [dr,inv_mul_cancel₀ (hl.trans_le (X.bound (pull Z q)).1).ne']

def periodic_difference (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  ((Y.F-X.F) ∘ pull Z) q - (e-b)*q.1 - (Y.c-X.c)*q.2

theorem difference_column (hl : 0 < l) (cZ : ContDiff ℝ 1 Z)
    (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1) (q : ℝ × ℝ) :
    fderiv ℝ (X.periodic_difference Y Z) q (1,0) =
      (Y.mom (pull Z q)-X.mom (pull Z q))/X.jac (pull Z q) - (e-b) := by
  have dz : Differentiable ℝ (pull Z) := (cZ.differentiable one_ne_zero).prodMk differentiable_snd
  have dv : Differentiable ℝ ((Y.F-X.F) ∘ pull Z) := ((Y.cf.sub X.cf).differentiable one_ne_zero).comp dz
  have d := (((dv q).hasFDerivAt.sub (hasFDerivAt_fst.const_mul (e-b))).sub
    (hasFDerivAt_snd.const_mul (Y.c-X.c))).fderiv
  change fderiv ℝ (X.periodic_difference Y Z) q = _ at d
  rw [d]
  simp only [sub_apply,smul_apply,smul_eq_mul,(X.pullback Y hl cZ ax q).2.2,
    X.inverse_column hl cZ ax q]
  change (X.jac (pull Z q))⁻¹ * _ - (e-b)*1 - (Y.c-X.c)*0 = _
  rw [div_eq_mul_inv]
  ring

theorem critical_elimination {m E : ℝ} (hl : 0 < l) (hm : 0 < m)
    (cZ : ContDiff ℝ 1 Z) (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1)
    (xa : ∀ q : ℝ × ℝ, Z (X.A q,q.2) = q.1)
    (low : ∀ z, m * |Y.mom z-X.mom z| ≤ |V z (Y.mom z)-V z (X.mom z)|)
    (err : ∀ z, |U z (Y.mom z)-V z (Y.mom z)| ≤ E) :
    ∃ q, let z := pull Z q
         η-ω = Y.jac z*(U z (Y.mom z)-V z (X.mom z)) ∧
         |Y.mom z-X.mom z| ≤ (|η-ω|/l+E)/m ∧
         |e-b| ≤ (|η-ω|/l+E)/m/l + |fderiv ℝ (X.periodic_difference Y Z) q (1,0)| := by
  obtain ⟨z,eq⟩ := X.critical_speed Y
  have speed : |U z (Y.mom z)-V z (X.mom z)| ≤ |η-ω|/l := by
    rw [le_div_iff₀ hl,eq,abs_mul,mul_comm _ l]
    exact mul_le_mul_of_nonneg_right ((Y.bound z).1.trans (le_abs_self _)) (abs_nonneg _)
  have dp : |Y.mom z-X.mom z| ≤ (|η-ω|/l+E)/m := by
    rw [le_div_iff₀ hm,mul_comm]
    have tr := abs_sub_le (V z (Y.mom z)) (U z (Y.mom z)) (V z (X.mom z))
    rw [abs_sub_comm (V z (Y.mom z)) (U z (Y.mom z))] at tr
    exact (low z).trans (tr.trans (by linarith [err z]))
  let q := (X.A z,z.2)
  have pz : pull Z q = z := Prod.ext (xa z) rfl
  refine ⟨q,?_⟩
  dsimp only
  rw [pz,X.difference_column Y hl cZ ax q,pz]
  refine ⟨eq,dp,?_⟩
  have pos : l ≤ X.jac z := (X.bound z).1
  have p : |(Y.mom z-X.mom z)/X.jac z| ≤ (|η-ω|/l+E)/m/l := by
    rw [abs_div,abs_of_pos (hl.trans_le pos)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hl pos).trans (div_le_div_of_nonneg_right dp hl.le)
  have a := abs_sub_le (e-b) ((Y.mom z-X.mom z)/X.jac z) 0
  rw [sub_zero,sub_zero,abs_sub_comm (e-b)] at a
  linarith

theorem difference_periods (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1)
    (xa : ∀ q : ℝ × ℝ, Z (X.A q,q.2) = q.1) :
    let v := X.periodic_difference Y Z
    (∀ x y, v (x+2*π,y) = v (x,y)) ∧
    ∀ x y, v (x,y+2*π) = v (x,y) := by
  obtain ⟨pa,pu,_⟩ := X.pullback_periods Y ax xa
  dsimp only [periodic_difference]
  constructor
  · intro x y
    rw [pa]
    ring
  · intro x y
    rw [pu]
    ring

theorem lower_speed {m : ℝ} (hm : 0 ≤ m)
    (bd : ∀ z, ∀ p ∈ uIcc (X.mom z) (Y.mom z), ∃ d, HasDerivAt (V z) d p ∧ m ≤ d)
    (z : ℝ × ℝ) : m * |Y.mom z-X.mom z| ≤ |V z (Y.mom z)-V z (X.mom z)| := by
  have aux (a b : ℝ) (lt : a < b) (h : Icc a b ⊆ uIcc (X.mom z) (Y.mom z)) :
      m * |b-a| ≤ |V z b - V z a| := by
    have dv : DifferentiableOn ℝ (V z) (Icc a b) := by
      intro p hp
      obtain ⟨_,d,_⟩ := bd z p (h hp)
      exact d.differentiableAt.differentiableWithinAt
    obtain ⟨p,hp,e⟩ := exists_deriv_eq_slope (V z) lt dv.continuousOn (dv.mono Ioo_subset_Icc_self)
    obtain ⟨d,hd,md⟩ := bd z p (h (Ioo_subset_Icc_self hp))
    rw [← (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp e,hd.deriv,abs_mul,abs_of_nonneg (hm.trans md)]
    exact mul_le_mul_of_nonneg_right md (abs_nonneg _)
  rcases lt_trichotomy (X.mom z) (Y.mom z) with lt|eq|gt
  · exact aux _ _ lt (by rw [uIcc_of_le lt.le])
  · simp [eq]
  · rw [abs_sub_comm,abs_sub_comm (V z (Y.mom z))]
    exact aux _ _ gt (by rw [uIcc_of_ge gt.le])

end PlasmaLean.Circular.CoilControl.TiltGraph
