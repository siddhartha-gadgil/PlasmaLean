/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltSquare

/-! # Excluding equal periods at distinct windings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace TiltGraph
variable {H V : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

variable {m M : ℝ}

theorem distinct (hl : 0 < l) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (d : Curvature X Y m M) (lt : ω < η) : e ≠ b := by
  intro eq
  subst e
  have same : Y.c = X.c := by
    have h := X.one_side Y hl hm hM d
    simp only [sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero,zero_add] at h
    apply le_antisymm <;> linarith
  let s := (η-ω)/(2*M*L^2)
  have pos : 0 < s := div_pos (sub_pos.mpr lt) (by positivity)
  obtain ⟨z,shift,v⟩ := X.test Y s
  rw [sub_self,zero_mul,zero_add] at shift
  rw [same,sub_self,sub_self,zero_mul,zero_add,zero_add] at v
  obtain ⟨lo,_,vel⟩ := tilt_convex hm.le (d.diff z) (d.curv z)
  have nn : 0 ≤ remainder X Y z := le_trans (by positivity) lo
  have j : X.jac z ∈ Icc l L := X.bound z
  have k : Y.jac z ∈ Icc l L := Y.bound z
  have sep : |Y.jac z - X.jac z| ≤ L := abs_le.mpr (by
    constructor <;> linarith [j.1,j.2,k.1,k.2])
  rw [shift,abs_mul,abs_of_pos pos] at vel
  have big : η-ω ≤ Y.jac z*(V z (Y.mom z)-V z (X.mom z)) := by
    by_contra! small
    linarith [mul_pos pos (sub_pos.mpr small)]
  have small := (le_abs_self _).trans (vel.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sep pos.le) hM.le))
  have bound := big.trans ((mul_le_mul_of_nonneg_left small (hl.le.trans k.1)).trans
    (mul_le_mul_of_nonneg_right k.2 (by positivity)))
  have cancel : s*(2*M*L^2) = η-ω := div_mul_cancel₀ _ (by positivity)
  linarith

theorem slope (hl : 0 < l) (hL : 0 < L) (hm : 0 < m) (hM : 0 < M)
    (d : Curvature X Y m M) (lt : ω < η) :
    (1/(M*L^2))*(η-ω) ≤ e-b ∧ e-b ≤ (1/(m*l^2))*(η-ω) := by
  obtain ⟨lo,up⟩ := X.quadratic Y hl hm hM d
  have nz := X.distinct Y hl hL hm hM d lt
  have p : 0 < e-b := pos_of_mul_pos_left
    ((mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr nz))).trans_le lo)
    (sub_pos.mpr lt).le
  have a : m*l^2*(e-b) ≤ η-ω := le_of_mul_le_mul_left (by linarith) p
  have u : η-ω ≤ M*L^2*(e-b) := le_of_mul_le_mul_left (by linarith) p
  constructor <;> field_simp <;> linarith

end TiltGraph

end PlasmaLean.Circular.CoilControl
