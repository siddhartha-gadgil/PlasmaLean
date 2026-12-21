/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftData

/-! # Fitting each correction into the geometric schedule -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Allowed
variable {q : Plan} {ω : ℝ} (w : Allowed q ω)

abbrev atStep (n : ℕ) := q.scale w.hw n

theorem factor (n : ℕ) : 2*amp (w.atStep n) q.L * size (w.atStep n) ≤ q.run.budget.cost n := by
  have bd : 2*amp (w.atStep n) q.L * (w.atStep n).K ≤ q.D := w.cost
  refine le_trans ?_ (q.run.cost n)
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right bd (q.run.budget.hn n)) (pow_pos (q.run.pos n) 12).le
  simp only [size,Scale.K,atStep,Plan.scale] at *
  convert h using 1
  ring

theorem half (n : ℕ) :
    amp (w.atStep n) q.L * size (w.atStep n) ≤ q.run.budget.cost n / 2 := by
  linarith [w.factor n]

theorem small (n : ℕ) : amp (w.atStep n) q.L * size (w.atStep n) ≤ q.r/2 := by
  linarith [w.half n,q.cost_le n,q.hr]

theorem size_le (n : ℕ) : size (w.atStep n) ≤ q.run.budget.cost n := by
  have a : 1 ≤ amp (w.atStep n) q.L := by
    unfold amp
    linarith [sq_nonneg q.L,q.hL,abs_nonneg (w.atStep n).ω]
  exact (le_mul_of_one_le_left ((w.atStep n).he.trans (w.atStep n).e_le_size) a).trans
    ((w.half n).trans (half_le_self (q.cost_nn n)))

theorem quadratic (n : ℕ) :
    2 * loss (w.atStep n) q.L q.r q.B * (w.atStep n).e^2 / (w.atStep n).σ^24 ≤
      q.run.budget.e (n+1) := by
  have bd : 2 * loss (w.atStep n) q.L q.r q.B ≤ q.A := w.rate
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bd (sq_nonneg _))
    (pow_pos (w.atStep n).hs _).le).trans (q.run.next n)

end Allowed

end PlasmaLean.Circular.CoilControl.Newton
