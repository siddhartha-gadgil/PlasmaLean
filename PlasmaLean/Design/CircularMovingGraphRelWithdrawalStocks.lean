/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalFlux

/-! # Density-scaled bounds for the fast stocks, ash count and loss -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

private theorem stock_cap {W Y : ℝ → ℝ} {b : ℝ} (h : t ∈ Icc 0 10) (hb : 0 ≤ b)
    (hw : W 0 = 0) (hd : ∀ s ∈ Icc 0 10, HasDerivAt W (Y s - 3*W s) s)
    (hy : ∀ s ∈ Icc 0 10, Y s ≤ b) : 3*W t ≤ b := by
  have e := stock_comparison (W := fun u => -W u) (Y := fun u => -Y u)
    (c := 3) (a := -b) (by norm_num) (by simp [hw]) h.1 (fun u hu => by
      convert (hd u (Icc_subset_Icc_right h.2 hu)).neg using 1
      ring) (fun u hu => neg_le_neg (hy u (Icc_subset_Icc_right h.2 hu)))
  linarith only [e,mul_nonneg hb (Real.exp_pos (-(3*t))).le]

theorem transfer_scaled (h : t ∈ Icc 0 10) : z.control.transfer t ≤ 0.00652*N :=
  stock_cap h (mul_nonneg (by norm_num) z.density_positive.le) z.s.zf z.s.df
    (fun _ g => (z.rate_scaled g).2.le)

theorem weight_cap (h : t ∈ Icc 0 10) : z.s.weight t ≤ 7.81*N := by
  have w := stock_cap h (mul_nonneg (by norm_num : (0:ℝ) ≤ 23.43) z.density_positive.le)
    z.s.zw z.s.dw (fun _ g => z.pressure_scaled g)
  linarith only [w]

theorem lost_scaled (h : t ∈ Icc 0 10) : z.s.lost t ≤ 0.4525*N*t := by
  rw [z.s.removal h]
  have i := Control.usable h z.control.r.cL
  have e := intervalIntegral.integral_mono_on h.1 i (intervalIntegrable_const (c := 0.4525*N))
    (fun s hs => z.loss_scaled (Icc_subset_Icc_right h.2 hs))
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at e

theorem ash_bounds (h : t ∈ Icc 0 10) :
    0 ≤ z.control.ash t ∧ z.control.ash t ≤ z.s.burn t := by
  obtain ⟨b,k,_⟩ := z.s.counts h
  change 0 ≤ z.s.burn t - z.s.fast t ∧ z.s.burn t - z.s.fast t ≤ z.s.burn t
  constructor <;> linarith only [b.1,k]

theorem conversion_weight (h : t ∈ Icc 0 10) :
    3556*z.s.burn t ≤ z.control.convertedEnergy t + z.s.weight t := by
  let x := fun s => 3556*z.s.burn s-z.s.weight s
  let f := fun s => 3556*z.control.r.rate s-(z.control.r.pressure s-3*z.s.weight s)
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2
  have w : ContinuousOn z.s.weight (Icc 0 10) :=
    fun v l => (z.s.dw v l).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc 0 10) :=
    (continuousOn_const.mul z.control.r.cR).sub
      (z.control.r.cU.sub (continuousOn_const.mul w))
  have i := Control.usable h cf
  have e := intervalIntegral.integral_mono_on h.1 i
    (Control.usable h z.control.continuous_convertedRate) (fun s hs => by
      change 3556*z.control.r.rate s-(z.control.r.pressure s-3*z.s.weight s) ≤ 3*z.s.energy s
      linarith only [(z.control.r.bounds s (sub hs)).2.1,(z.s.transferred (sub hs)).2.1])
  have dx (s) (g : s ∈ uIcc 0 t) : HasDerivAt x (f s) s := by
    rw [uIcc_of_le h.1] at g
    exact ((z.s.db s (sub g)).const_mul 3556).sub (z.s.dw s (sub g))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dx i,show x 0 = 0 by
    simp [x,z.s.zb,z.s.zw],sub_zero] at e
  exact sub_le_iff_le_add.mp e

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
