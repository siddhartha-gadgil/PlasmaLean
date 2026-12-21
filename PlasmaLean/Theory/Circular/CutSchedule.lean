/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Integer Fourier cutoffs for a smoothed circle iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Schedule

def nextSize (k : ℕ) := Nat.sqrt (k^3) + 1

structure Growth (x y : ℝ) : Prop where
  large : 2^64 ≤ x
  double : 2*x ≤ y
  lower : x^3 ≤ y^2
  upper : y^2 ≤ 4*x^3

theorem growth {k : ℕ} (hk : 2^64 ≤ k) : Growth k (nextSize k) := by
  have l : (2:ℝ)^64 ≤ k := by exact_mod_cast hk
  have h : 4 ≤ (k:ℝ) := by linarith
  have hn : (k:ℝ)^3 ≤ (nextSize k : ℝ)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (k^3)).le
  have hp : ((nextSize k : ℝ)-1)^2 ≤ (k:ℝ)^3 := by
    simp only [nextSize,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact_mod_cast Nat.sqrt_le' (k^3)
  have p : (2:ℝ)*k ≤ nextSize k := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))]
  refine ⟨l,p,hn,?_⟩
  nlinarith [sq_nonneg ((nextSize k:ℝ)-2)]

variable {x y : ℝ} (g : Growth x y)
include g

theorem Growth.big : 16 ≤ x := by linarith [g.large]
theorem Growth.pos : 0 < x := by linarith [g.big]
theorem Growth.pos' : 0 < y := by linarith [g.big,g.double]
theorem Growth.sq : y ≤ x^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  apply g.upper.trans
  have h := mul_le_mul_of_nonneg_right (show 4 ≤ x by linarith [g.big])
    (show 0 ≤ x^3 from pow_nonneg g.pos.le _)
  exact h.trans_eq (by ring)

theorem Growth.target : y^64 ≤ x^97 := by
  calc
    y^64 = (y^2)^32 := by ring
    _ ≤ (4*x^3)^32 := pow_le_pow_left₀ (sq_nonneg _) g.upper _
    _ = 2^64*x^96 := by ring
    _ ≤ x*x^96 := mul_le_mul_of_nonneg_right g.large (pow_nonneg g.pos.le _)
    _ = x^97 := by ring

theorem Growth.tail : x^280 / y^256 ≤ 1 / x^104 := by
  have hx := g.pos
  have hy := g.pos'
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (show x^280*x^104 = (x^3)^128 by ring).le.trans
    ((pow_le_pow_left₀ (by positivity) g.lower 128).trans_eq (by ring))

theorem Growth.increment : 1/x^2 ≤ 1/x - 1/y := by
  have hx := g.pos
  have hy := g.pos'
  have a : 1/y ≤ 1/(2*x) := one_div_le_one_div_of_le (by positivity) g.double
  apply le_trans _ (sub_le_sub_left a _)
  field_simp
  linarith [g.big]

theorem Growth.low {j : ℕ} (hj : j ≤ 20) :
    3*y^(j+1)*(1/x^52) ≤ 1/x^2 := by
  have hx := g.pos
  have hy := g.pos'
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h := pow_le_pow_left₀ hy.le g.sq (j+1)
  calc
    _ ≤ x*(x^2)^(j+1)*x^2 := by gcongr; linarith [g.big]
    _ = x^(1+2*(j+1)+2) := by ring
    _ ≤ x^52 := pow_le_pow_right₀ (by linarith [g.big]) (by omega)

theorem Growth.high (j : ℕ) {M : ℝ} (hm : M ≤ x) :
    x^(j+2) + 3*y^(j+1)*M ≤ y^(j+2) := by
  have hx := g.pos
  have hy := g.pos'
  have half : x^(j+2) ≤ y^(j+2)/2 := by
    rw [le_div_iff₀ (by norm_num),pow_succ _ (j+1),pow_succ _ (j+1),mul_assoc]
    apply mul_le_mul (pow_le_pow_left₀ hx.le (by linarith [g.double]) _)
      (by linarith [g.double]) (by positivity) (by positivity)
  have far : 6*x ≤ y := by
    apply le_of_sq_le_sq _ hy.le
    apply le_trans _ g.lower
    nlinarith [mul_le_mul_of_nonneg_right (show 36 ≤ x by linarith [g.large]) (sq_nonneg x)]
  have a := mul_le_mul_of_nonneg_left (show 6*M ≤ y by linarith) (pow_nonneg hy.le (j+1))
  rw [pow_succ y (j+1)] at half ⊢
  linarith

theorem Growth.embedding (j : ℕ) (hj : 12 < j) :
    x^(j-12) + 3*y^(j+1)*(1/x^52) ≤ y^(j-12) := by
  have hx := g.pos
  have hy := g.pos'
  have l : 1 ≤ x := by linarith [g.big]
  have half : x^(j-12)*2 ≤ y^(j-12) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j-12 ≠ 0)
    rw [hn,pow_succ,pow_succ,mul_assoc,mul_comm x 2]
    exact mul_le_mul (pow_le_pow_left₀ hx.le (by linarith [g.double]) _) g.double
      (by positivity) (by positivity)
  have a : 6*y^13 ≤ x^52 := by
    calc
      _ ≤ x*(x^2)^13 := mul_le_mul (by linarith [g.big])
        (pow_le_pow_left₀ hy.le g.sq _) (by positivity) hx.le
      _ = x^27 := by ring
      _ ≤ x^52 := pow_le_pow_right₀ l (by norm_num)
  have b : 3*y^(j+1)*(1/x^52) ≤ y^(j-12)/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),
      show j+1 = j-12+13 by omega,pow_add]
    linarith [mul_le_mul_of_nonneg_left a (pow_nonneg hy.le (j-12))]
  linarith

theorem Growth.filtered : 3*y*(1/x^52) ≤ 1/x^49 := by
  have hx := g.pos
  have hy := g.pos'
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ x*x^2*x^49 := by gcongr; linarith [g.big]; exact g.sq
    _ = x^52 := by ring

theorem Growth.advance {A J v ε : ℝ}
    (ha : A ≤ x^280) (hj : J ≤ 1/x^104) (hv : |v| ≤ 1/x^49) (he : ε ≤ 1) :
    A/y^256 + (1+2*(y-1))*J + ε*v^2 ≤ 1/y^64 := by
  have hx := g.pos
  have hy := g.pos'
  have a := (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ y^256)).trans g.tail
  have b : (1+2*(y-1))*J ≤ x^3*(1/x^104) := by
    apply le_trans (mul_le_mul_of_nonneg_left hj (by linarith [g.double,g.big]))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [g.sq,mul_le_mul_of_nonneg_right g.big (sq_nonneg x)]
  have d : ε*v^2 ≤ (1/x^49)^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) he).trans
      ((sq_abs v).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hv 2))
  apply (add_le_add (add_le_add a b) d).trans
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) g.target)
  have f : 1/x^104 + x^3*(1/x^104) + (1/x^49)^2 = (1+x^3+x^6)/x^104 := by
    field_simp

  rw [f,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have l : 1 ≤ x := by linarith [g.big]
  calc
    _ ≤ (x^6+x^6+x^6)*x^97 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact add_le_add (add_le_add (one_le_pow₀ l) (pow_le_pow_right₀ l (by norm_num))) le_rfl
    _ = 3*x^103 := by ring
    _ ≤ x*x^103 := mul_le_mul_of_nonneg_right (by linarith [g.big]) (by positivity)
    _ = x^104 := by ring

end PlasmaLean.Circular.Schedule
