/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalClock
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalStocks

/-! # Fast pressure exceeds the pressure removed from reacted fuel on every prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

private theorem weight_chord {b k : ℝ} (hb : b ∈ Icc (3:ℝ) 10) (h : t ∈ Icc 0 b)
    (hk : 0 ≤ k) (exp_bound : k ≤ exp (-(0.043*b))) :
    3556*0.0063725*k/3*0.9997*N*t ≤ b*z.s.weight t := by
  have p := Icc_subset_Icc_right hb.2 h
  have v : 0 < b := by linarith only [hb.1]
  have y (s : ℝ) (e : s ∈ Icc 0 t) : 3556*0.0063725*k*N ≤ z.control.r.pressure s := by
    have g := Icc_subset_Icc_right p.2 e
    have l : k ≤ exp (-0.043*s) :=
      exp_bound.trans (Real.exp_le_exp.mpr (by linarith only [e.2,h.2]))
    have r := mul_le_mul_of_nonneg_left l z.density_positive.le
    have u := (z.rate_scaled g).1
    linarith only [r,u,(z.control.r.bounds s g).2.1]
  have j := stock_comparison (W := z.s.weight) (Y := z.control.r.pressure)
    (by norm_num : (0:ℝ) < 3) z.s.zw h.1
    (fun _ hs => z.s.dw _ (Icc_subset_Icc_right p.2 hs)) y
  have m : exp (-(3*b)) ≤ 0.0003 :=
    (Real.exp_le_exp.mpr (by linarith only [hb.1] : -(3*b) ≤ -9)).trans clock_constants.2.2.2
  have l : 0.9997*t ≤ b*(1-exp (-(3*t))) := by
    linarith only [exp_average (c:=3) v h,mul_le_mul_of_nonneg_right m h.1]
  have g := mul_le_mul_of_nonneg_left l (mul_nonneg hk z.density_positive.le)
  have u := mul_le_mul_of_nonneg_left j v.le
  linarith only [g,u]

theorem weight_floor (h : t ∈ Icc 0 10) : 0.491*N*t ≤ z.s.weight t := by
  have e := z.weight_chord (b:=10) (k:=0.65041) (by norm_num) h (by norm_num)
    (by rw [show -((0.043:ℝ)*10) = -0.43 by norm_num]; exact clock_constants.1)
  linarith only [e,mul_nonneg z.density_positive.le h.1]

theorem weight_early (h : t ∈ Icc 0 3) : 2.21*N*t ≤ z.s.weight t := by
  have e := z.weight_chord (b:=3) (k:=0.8789) (by norm_num) h (by norm_num)
    (by rw [show -((0.043:ℝ)*3) = -0.129 by norm_num]; exact clock_constants.2.2.1)
  linarith only [e,mul_nonneg z.density_positive.le h.1]

theorem weight_margin (h : t ∈ Icc 0 10) :
    0.0385*N*t ≤ z.s.weight t - z.s.lost t := by
  linarith only [z.weight_floor h,z.lost_scaled h]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
