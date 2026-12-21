/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeDefs
public import PlasmaLean.Design.CircularModeDivisor
public import PlasmaLean.Design.CircularModeSum

/-! # Summable bounds for polynomially weighted modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def major (A σ : ℝ) (n : ℕ) (k : Mode) :=
  A * (n.factorial / (σ/2)^n) * Real.exp (-(σ/2*lengthK k))

theorem major_sum {A σ : ℝ} (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1) (n : ℕ) :
    Summable (major A σ n) ∧ (∑' k, major A σ n k) ≤
      36*2^n*n.factorial*A/σ^(n+2) := by
  obtain ⟨sm,le⟩ := mode_sum (half_pos hs) (by linarith)
  refine ⟨sm.mul_left _,?_⟩
  unfold major lengthK
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left le (by positivity)).trans ?_
  apply le_of_eq
  rw [pow_add,div_pow]
  field_simp
  ring

theorem major_bound {A σ : ℝ} (ha : 0 ≤ A) (hs : 0 < σ) (n : ℕ) (k : Mode) :
    A*lengthK k^n * Real.exp (-(σ*lengthK k)) ≤ major A σ n k := by
  have p : 0 ≤ lengthK k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have le := exp_power p (half_pos hs) n
  unfold major
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le ha)
    (Real.exp_pos (-(σ/2*lengthK k))).le using 1
  rw [← mul_assoc, mul_assoc (A * _),← Real.exp_add]
  ring_nf

def Decay (a : Mode → ℂ) (A s : ℝ) (n : ℕ) :=
  ∀ k, ‖a k‖ ≤ A * lengthK k^n * Real.exp (-(s*lengthK k))

def series (a : Mode → ℂ) (z : Angles) := ∑' k, a k * wave k z

end PlasmaLean.Circular.CoilControl.Newton
