/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Gaussian moment envelopes for the thermal speed bins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory

/-- The argument x is squared speed. The energy weight includes one
additional power of x before any constant normalizing factors. -/
def weight (β : ℝ) (energy : Bool) (x : ℝ) :=
  ENNReal.ofReal ((if energy then x else 1)*Real.exp (-β*x))

def envelope (β : ℝ) (n : ℕ) := ((n:ℝ)+1)^2*Real.exp (-β*(n:ℝ))

theorem envelope_nonneg (β : ℝ) (n : ℕ) : 0 ≤ envelope β n := by
  unfold envelope
  positivity

theorem measurable_weight (β : ℝ) (energy : Bool) : Measurable (weight β energy) := by
  unfold weight
  cases energy <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem weight_le {β x : ℝ} {n : ℕ} (hb : 0 < β) (energy : Bool)
    (hx : x ∈ Icc ((n:ℝ)^2) (((n:ℝ)+1)^2)) :
    weight β energy x ≤ ENNReal.ofReal (envelope β n) := by
  have h : n ≤ n^2 := by nlinarith
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast h
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul _ _ (Real.exp_pos _).le (sq_nonneg _)
  · split
    · exact hx.2
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hn.trans hx.1) (by linarith))

theorem summable_envelope {β : ℝ} (hb : 0 < β) :
    Summable (fun n : ℕ => (2*((n:ℝ)+1))^3 * envelope β n * ((n:ℝ)+1)^2) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 7 hb).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  apply (hs.mul_left (8 * Real.exp β)).congr
  intro n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, envelope]
  rw [show -β * (n:ℝ) = β + -β * ((n:ℝ)+1) by ring, Real.exp_add]
  ring

end PlasmaLean.Circular.Liouville
