/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStocks

/-! # An integrating-factor comparison for a fast-product inventory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Diagnostic

def span (c t : ℝ) := (1 - Real.exp (-(c*t)))/c

/-- A fast population starts empty. Its source is decreasing, but over
every prefix the earlier rate is bounded by an exponential multiple
of the terminal rate. A second comparison is applied to the negative
of the inventory multiplied by the backward exponential. -/
theorem window {F r : ℝ → ℝ} {t : ℝ}
    (h : 0 ≤ t) (p : 0 < r t) (z : F 0 = 0)
    (d : ∀ s ∈ Icc 0 t, HasDerivAt F (r s - 3*F s) s)
    (v : ∀ s ∈ Icc 0 t, r t ≤ r s ∧ r s ≤ Real.exp (0.043*(t-s))*r t) :
    F t / r t ∈ Icc (span 3 t) (span 2.957 t) := by
  have l := stock_comparison (by norm_num : (0:ℝ) < 3) z h (Y:=r)
    d (fun s e => (v s e).1)
  let e := fun s => Real.exp (0.043*(s-t))
  have a (s) : HasDerivAt e (0.043*e s) s := by
    convert! (((hasDerivAt_id' s).sub_const t).const_mul (0.043:ℝ)).exp using 1
    unfold e
    ring
  have b : e t = 1 := by simp [e]
  have u := stock_comparison (W:=fun s => -(e s * F s)) (Y:=fun s => -(e s * r s))
    (a:= -r t) (by norm_num : (0:ℝ) < 2.957) (by simp [z]) h (fun s k => by
      convert! ((a s).mul (d s k)).neg using 1
      ring) (fun s k => by
        apply neg_le_neg
        refine (mul_le_mul_of_nonneg_left (v s k).2 (Real.exp_pos _).le).trans_eq ?_
        rw [← mul_assoc,← Real.exp_add,show 0.043*(s-t)+0.043*(t-s) = 0 by ring,
          Real.exp_zero,one_mul])
  rw [b,one_mul] at u
  refine ⟨(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · unfold span
    linarith only [l]
  unfold span
  apply neg_le_neg_iff.mp
  convert! u using 1
  ring

theorem numeric {x t : ℝ} (h : 2 ≤ t) (b : x ∈ Icc (span 3 t) (span 2.957 t)) :
    x ∈ Ioo 0.3325 0.3382 := by
  have a := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6) 16
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have c : 400 < Real.exp (3*t) := (show (400:ℝ) < Real.exp 6 by linarith only [a]).trans_le
    (Real.exp_le_exp.mpr (by linarith only [h]))
  have d : Real.exp (-(3*t)) < 1/400 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) c
  rcases b with ⟨l,u⟩
  unfold span at l u
  refine ⟨by linarith only [l,d], u.trans_lt ((div_lt_iff₀ (by norm_num : (0:ℝ) < 2.957)).mpr ?_)⟩
  linarith only [Real.exp_pos (-(2.957*t))]

end Diagnostic

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
