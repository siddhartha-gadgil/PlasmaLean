/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyReal

/-! # Decay from half-order translation estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace




namespace Frequency


theorem half_weight (k l : ℤ × ℤ) :
    Real.sqrt (R k 0) * Real.sqrt (R l 0) ≤ 2 * R k l * min (R k 0) (R l 0) := by
  have pk := one_le k 0
  have pl := one_le l 0
  have pr := one_le k l
  have h := abs_le.mp (diff_le k l)
  have hp := le_max_left (R k 0) (R l 0)
  have hq := le_max_right (R k 0) (R l 0)
  have m : Real.sqrt (R k 0) * Real.sqrt (R l 0) ≤ max (R k 0) (R l 0) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ R k 0),Real.sq_sqrt (by linarith : 0 ≤ R l 0),sq]
    exact mul_le_mul hp hq (by linarith) (by positivity)
  apply m.trans
  rcases le_total (R k 0) (R l 0) with e|e
  · rw [min_eq_left e,max_eq_right e]
    nlinarith
  · rw [min_eq_right e,max_eq_left e]
    nlinarith

theorem half_decay (n : ℕ) (k l : ℤ × ℤ) (a : ℂ) {B : ℝ} (pb : 0 ≤ B)
    (base : ‖a‖ ≤ B * (Real.sqrt (R k 0) * Real.sqrt (R l 0)))
    (dx : ‖iteratedDeriv (n+1) (translate ((k.1:ℝ)-l.1) a) 0‖ ≤
      B * (Real.sqrt (R k 0) * Real.sqrt (R l 0)))
    (dy : ‖iteratedDeriv (n+1) (translate ((k.2:ℝ)-l.2) a) 0‖ ≤
      B * (Real.sqrt (R k 0) * Real.sqrt (R l 0))) :
    ‖a‖ * R k l ^ n ≤ (3^(n+1) * (2*B)) * min (R k 0) (R l 0) := by
  have e := mul_le_mul_of_nonneg_left (half_weight k l) pb
  rw [← mul_assoc B (2 * R k l)] at e
  have h := translation_decay (n+1) k l a (base.trans e) (dx.trans e) (dy.trans e)
  rw [pow_succ (R k l)] at h
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one (one_le k l))
  convert h using 1 <;> ring

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
