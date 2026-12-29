/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalRate

/-! # Averaged survival bounds throughout the operating interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem clock_constants :
    0.65041 ≤ Real.exp (-0.43) ∧ Real.exp (-0.43) ≤ 0.65051 ∧
    0.8789 ≤ Real.exp (-0.129) ∧ Real.exp (-9) ≤ 0.0003 := by
  have e := Real.exp_bound' (x := 0.43) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  have f := Real.exp_bound' (x := 0.129) (by norm_num) (by norm_num) (n:=6) (by norm_num)
  have g := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9) 10
  have k := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.43) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at e f g k
  rw [Real.exp_neg,Real.exp_neg,Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _),
    inv_le_comm₀ (Real.exp_pos _) (by norm_num),le_inv_comm₀ (by norm_num) (Real.exp_pos _),
    inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exp_average {b c : ℝ} (hb : 0 < b) (h : t ∈ Icc 0 b) :
    (1-Real.exp (-(c*b)))*t ≤ b*(1-Real.exp (-(c*t))) := by
  have v : 0 ≤ t/b := div_nonneg h.1 hb.le
  have x : 0 ≤ 1-t/b := sub_nonneg.mpr ((div_le_one hb).mpr h.2)
  have w := convexOn_exp.2 (Set.mem_univ (-(c*b))) (Set.mem_univ 0) v x (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at w
  rw [show t/b * -(c*b) = -(c*t) by field_simp] at w
  have i := mul_le_mul_of_nonneg_left w hb.le
  field_simp at i
  ring_nf at i ⊢
  linarith only [i]

theorem burn_floor (h : t ∈ Icc 0 10) : 0.005179*N*t ≤ z.s.burn t := by
  let B := fun s : ℝ => 0.0063725*N / 0.043 * (1 - Real.exp (-0.043*s))
  have db (s : ℝ) : HasDerivAt B (0.0063725*N * Real.exp (-0.043*s)) s := by
    convert ((((hasDerivAt_id' s).const_mul (-0.043)).exp.const_sub 1).const_mul
      (0.0063725*N / 0.043)) using 1
    ring
  have ie : IntervalIntegrable (fun s : ℝ => 0.0063725*N * Real.exp (-0.043*s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have l := intervalIntegral.integral_mono_on h.1 ie (Control.usable h z.control.r.cR)
    (fun _ hs => (z.rate_scaled (Icc_subset_Icc_right h.2 hs)).1.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => db s) ie,
    show B 0 = 0 by simp [B],sub_zero] at l
  rw [z.s.events h]
  refine le_trans ?_ l
  have v := exp_average (c:=0.043) (by norm_num) h
  rw [show -((0.043:ℝ)*10) = -0.43 by norm_num] at v
  have w := mul_le_mul_of_nonneg_right clock_constants.2.1 h.1
  have x : 0.34949*t ≤ 10*(1-exp (-(0.043*t))) := by linarith only [w,v]
  unfold B
  rw [neg_mul]
  have f := mul_le_mul_of_nonneg_left x z.density_positive.le
  have g := mul_nonneg z.density_positive.le h.1
  norm_num at f g ⊢
  ring_nf at f g ⊢
  linarith only [f,g]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
