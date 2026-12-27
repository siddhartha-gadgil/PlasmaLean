/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Integer enclosures of the exponentials in the accepted D–T kernel -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set

/-- The ratio has its mathematical meaning even when not in lowest terms. -/
structure Ratio where
  n : ℕ
  d : ℕ

namespace Ratio

noncomputable def value (r : Ratio) : ℝ := (r.n:ℝ) / r.d

def times (r s : Ratio) : Ratio := ⟨r.n * s.n, r.d * s.d⟩

def power (r : Ratio) (p : ℕ) : Ratio := ⟨r.n ^ p, r.d ^ p⟩

def le (r s : Ratio) : Bool := Nat.ble (r.n*s.d) (s.n*r.d)

theorem times_val (r s : Ratio) : (r.times s).value = r.value * s.value := by
  simp [value, times, div_mul_div_comm]

theorem power_val (r : Ratio) (p : ℕ) : (r.power p).value = r.value ^ p := by
  simp [value, power, div_pow]

theorem nonneg (r : Ratio) : 0 ≤ r.value := by unfold value; positivity

theorem le_sound {r s : Ratio} (hr : 0 < r.d) (hs : 0 < s.d)
    (h : r.le s = true) : r.value ≤ s.value := by
  have cmp : r.n*s.d ≤ s.n*r.d := Nat.le_of_ble_eq_true h
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs)).2
  exact_mod_cast cmp

end Ratio

/-- Degree six Taylor numerator for x / y, scaled by 7! y^7. -/
def poly (x y : ℕ) : ℕ :=
  5040*y^7 + 5040*x*y^6 + 2520*x^2*y^5 + 840*x^3*y^4 +
    210*x^4*y^3 + 42*x^5*y^2 + 7*x^6*y

theorem poly_pos (x y : ℕ) (hy : 0 < y) : 0 < poly x y := by
  unfold poly
  positivity

/-- (x / y) is in the unit interval. -/
theorem taylor {x y : ℕ} (hy : 0 < y) (h : x ≤ y) :
    exp ((x:ℝ)/y) ∈ Icc ((poly x y:ℝ)/(5040*y^7))
      (((poly x y:ℝ)+2*x^7)/(5040*y^7)) := by
  have yp : 0 < (y:ℝ) := by exact_mod_cast hy
  have nn : 0 ≤ (x:ℝ)/y := by positivity
  have le : (x:ℝ)/y ≤ 1 := (div_le_one yp).mpr (by exact_mod_cast h)
  have hl := Real.sum_le_exp_of_nonneg nn 7
  have hu := Real.exp_bound' nn le (n := 7) (by norm_num)
  have hh : (∑ i ∈ Finset.range 7, ((x:ℝ)/y)^i/i.factorial) =
      (poly x y:ℝ)/(5040*y^7) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, poly]
    field_simp
    ring
  rw [hh] at hl hu
  refine ⟨hl,hu.trans ?_⟩
  norm_num [Nat.factorial]
  field_simp
  linarith [show 0 ≤ (x:ℝ)^7 by positivity]

def expLo (x y : ℕ) : Ratio :=
  Ratio.power ⟨5040*(32*y)^7, poly x (32*y) + 2*x^7⟩ 32

def expHi (x y : ℕ) : Ratio :=
  Ratio.power ⟨5040*(32*y)^7, poly x (32*y)⟩ 32

theorem expLo_pos {x y : ℕ} (hy : 0 < y) : 0 < (expLo x y).d :=
  pow_pos (Nat.add_pos_left (poly_pos x _ (by positivity : 0 < 32*y)) _) _

theorem expHi_pos {x y : ℕ} (hy : 0 < y) : 0 < (expHi x y).d :=
  pow_pos (poly_pos x _ (by positivity : 0 < 32*y)) _

theorem exp_interval {x y : ℕ} (hy : 0 < y) (h : x ≤ 32*y) :
    exp (-((x:ℝ)/y)) ∈ Icc (expLo x y).value (expHi x y).value := by
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have hp : 0 < (poly x (32*y):ℝ) := Nat.cast_pos.mpr (poly_pos x _ (by positivity))
  have ⟨l,u⟩ := taylor (by positivity) h
  have e : -((x:ℝ)/y) = (↑(32:ℕ):ℝ) * -((x:ℝ)/↑(32*y)) := by
    push_cast
    ring
  rw [e, Real.exp_natCast_mul, Real.exp_neg]
  unfold expLo expHi
  rw [Ratio.power_val, Ratio.power_val]
  simp only [Ratio.value, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at *
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    simpa only [inv_div] using inv_anti₀ (Real.exp_pos _) u
  · apply pow_le_pow_left₀ (by positivity)
    simpa only [inv_div] using inv_anti₀ (by positivity) l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
