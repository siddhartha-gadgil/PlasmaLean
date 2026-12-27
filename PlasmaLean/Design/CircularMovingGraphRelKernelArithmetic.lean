/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelPanel

/-! # Integer endpoints for the widened Bosch panel samples -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Ratio)

/-- Common denominator for the widened endpoints. -/
def scale : ℕ := 320000

/-- Integer numerator of the widened left endpoint. -/
def lo (i : ℕ) := 9997*i

/-- Integer numerator of the right endpoint. -/
def hi (i : ℕ) := 10000*(i+1)

/-- Real endpoint represented by an integer on the common widened grid. -/
def endpoint (x : ℕ) : ℝ := (x:ℝ)/scale

/-- Integer endpoints recover both real samples. -/
theorem endpoints (i : ℕ) : endpoint (lo i) = left i ∧ endpoint (hi i) = right i := by
  unfold endpoint lo hi left right node scale
  push_cast
  constructor <;> ring

/-- Cleared numerator polynomial at an endpoint. -/
def nom (c x : ℕ) :=
  69270*scale^3 + 745400000*x*scale^2 + 2050000*x^2*scale + c*x^3

/-- Cleared denominator. Its negative quadratic term has a separate argument. -/
def den (x y : ℕ) :=
  10^8*scale^4 + 6380000000*x*scale^3 + 6981*x^3*scale + 17280*x^4 -
    99500000*y^2*scale^2

/-- Exact factor recovered from the integer numerator. -/
theorem nom_val (c x : ℕ) : (nom c x : ℝ) = (scale:ℝ)^3 * Bosch.numerator c (endpoint x) := by
  unfold nom Bosch.numerator endpoint scale
  push_cast
  ring

/-- The positive denominator check excludes truncation in natural subtraction. -/
theorem den_val {x y : ℕ} (p : 0 < den x y) :
    (den x y : ℝ) = 10^8*(scale:ℝ)^4*Bosch.denominator (endpoint x) (endpoint y) := by
  unfold den at p ⊢
  rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp p).le]
  unfold endpoint Bosch.denominator scale
  push_cast
  ring

/-- Squared speed and rational factor, omitting only the exponential. -/
def base (c u x y : ℕ) : Ratio :=
  ⟨(nom c x*10^8*scale^2)^2 * (320435326800000*x),
    (10^9*y*den y x)^2 * (scale*u)⟩

/-- The integer expression is the same prefactor as in the analytic enclosure. -/
theorem base_val {x y : ℕ} (c u : ℕ) (p : 0 < den y x) :
    (base c u x y).value = Bosch.prefK c u (endpoint x) (endpoint y) := by
  simp only [Ratio.value,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,nom_val,den_val p]
  unfold Bosch.prefK endpoint scale
  push_cast
  ring

/-- A lower exponential argument at the right, and an upper one at the left,
in millionths. The integer checks use only squaring and cross multiplication. -/
def expOk (i a b : ℕ) :=
  Nat.ble a 32000000 && Nat.ble b 32000000 &&
  Nat.ble (a^2*hi i) (scale*34382700^2) &&
  Nat.ble (scale*34382700^2) (b^2*lo i)

/-- The original exponential enclosures apply to both widened endpoints. -/
theorem exp_bounds {i a b : ℕ} (g : i ∈ grid) (ok : expOk i a b = true) :
    (Bosch.expLo b 1000000).value ≤ exp (-Bosch.gamow (left i)) ∧
    exp (-Bosch.gamow (right i)) ≤ (Bosch.expHi a 1000000).value := by
  obtain ⟨_,_,l,q,r,_⟩ := node_bounds g
  have p := l.trans_le (q.trans r.le)
  simp only [expOk,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sa,sb⟩,ca⟩,cb⟩ := ok
  have x : (a:ℝ)/1000000 ≤ Bosch.gamow (right i) := by
    rw [Bosch.gamow,le_div_iff₀ (sqrt_pos.mpr p)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt p.le,← (endpoints i).2]
    have ar : (a:ℝ)^2 * hi i ≤ (scale:ℝ)*34382700^2 := by
      exact_mod_cast Nat.le_of_ble_eq_true ca
    unfold endpoint scale at *
    push_cast at ar ⊢
    linarith only [ar]
  have y : Bosch.gamow (left i) ≤ (b:ℝ)/1000000 := by
    rw [Bosch.gamow,div_le_iff₀ (sqrt_pos.mpr l)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt l.le,← (endpoints i).1]
    have br : (scale:ℝ)*34382700^2 ≤ (b:ℝ)^2 * lo i := by
      exact_mod_cast Nat.le_of_ble_eq_true cb
    unfold endpoint scale at *
    push_cast at br ⊢
    linarith only [br]
  have el := (Bosch.exp_interval (x := b) (y := 1000000) (by norm_num)
    (Nat.le_of_ble_eq_true sb)).1
  have eu := (Bosch.exp_interval (x := a) (y := 1000000) (by norm_num)
    (Nat.le_of_ble_eq_true sa)).2
  push_cast at el eu
  exact ⟨el.trans (exp_le_exp.mpr (neg_le_neg y)),(exp_le_exp.mpr (neg_le_neg x)).trans eu⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
