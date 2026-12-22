/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Spacing of rationals with comparable denominators -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

theorem farey_spacing {N j l : ℕ} (hj : j ∈ Ico N (2*N)) (hl : l ∈ Ico N (2*N))
    (hn : 0 < N) (k m : ℤ) (a : ℝ)
    (eq : ⌊4*(N:ℝ)^2*((k:ℝ)/j-a)⌋ = ⌊4*(N:ℝ)^2*((m:ℝ)/l-a)⌋) :
    (k:ℝ)/j = (m:ℝ)/l := by
  have jp : (0:ℝ) < j := by exact_mod_cast hn.trans_le hj.1
  have lp : (0:ℝ) < l := by exact_mod_cast hn.trans_le hl.1
  have jl : (j:ℝ)*l ≤ 4*(N:ℝ)^2 := by
    rw [show 4*(N:ℝ)^2 = (2*N)*(2*N) by ring]
    exact mul_le_mul (by exact_mod_cast hj.2.le) (by exact_mod_cast hl.2.le)
      lp.le (by positivity)
  let x := 4*(N:ℝ)^2*((k:ℝ)/j-a)
  let y := 4*(N:ℝ)^2*((m:ℝ)/l-a)
  change ⌊x⌋ = ⌊y⌋ at eq
  have diff : |x-y| < 1 := by
    have e := Int.floor_le x
    have f := Int.lt_floor_add_one x
    rw [eq] at e f
    exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one y], by linarith [Int.floor_le y]⟩
  have b : |(k:ℝ)*l-m*j| < 1 := by
    rw [show (k:ℝ)*l-m*j = ((k:ℝ)/j-m/l)*(j*l) by field_simp, abs_mul,
      abs_of_pos (mul_pos jp lp)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left jl (abs_nonneg _))
    rw [← abs_of_pos (by positivity : 0 < 4*(N:ℝ)^2), ← abs_mul]
    convert diff using 2
    unfold x y
    ring
  have e : |k*(l:ℤ)-m*j| < 1 := by exact_mod_cast b
  apply (div_eq_div_iff jp.ne' lp.ne').mpr
  have E : k*(l:ℤ) = m*j := by rw [abs_lt] at e; omega
  exact_mod_cast E

end PlasmaLean.Circular.CoilControl
