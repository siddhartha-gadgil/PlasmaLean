/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalExcess

/-! # Interval form of the late cooling rate inequality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Control

variable (c : Control) {s t : ℝ}

theorem continuous_excess : ContinuousOn c.excessHeat (Icc 0 10) := by
  have hc : (0:ℝ) ≤ 10 := by norm_num
  have a := intervalIntegral.continuousOn_primitive_interval'
    (c.continuous_C.intervalIntegrable_of_Icc (μ:=volume) hc) left_mem_uIcc
  have b := intervalIntegral.continuousOn_primitive_interval'
    (c.continuous_convertedRate.intervalIntegrable_of_Icc (μ:=volume) hc) left_mem_uIcc
  rw [uIcc_of_le hc] at a b
  exact a.sub b

theorem excess_interval (i : s ∈ Icc 0 10) (j : t ∈ Icc 0 10) (k : s ≤ t) :
    c.excessHeat t - c.excessHeat s = ∫ u in s..t, c.C u - 3*c.s.energy u := by
  have a : Icc s t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc i.1 j.2
  have x := (c.continuous_C.mono a).intervalIntegrable_of_Icc (μ:=volume) k
  have y := (c.continuous_convertedRate.mono a).intervalIntegrable_of_Icc (μ:=volume) k
  have e := intervalIntegral.integral_add_adjacent_intervals (usable i c.continuous_C) x
  have f := intervalIntegral.integral_add_adjacent_intervals (usable i c.continuous_convertedRate) y
  rw [intervalIntegral.integral_sub x y]
  unfold excessHeat controllerOutput convertedEnergy
  rw [← e,← f]
  ring

end Control

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem excess_decay {s : ℝ} (i : s ∈ Icc 3 10) (j : t ∈ Icc 3 10) (k : s ≤ t) :
    z.control.excessHeat t - z.control.excessHeat s ≤ -N*(t-s) := by
  have a : Icc s t ⊆ Icc (0:ℝ) 10 :=
    Icc_subset_Icc ((by norm_num : (0:ℝ) ≤ 3).trans i.1) j.2
  have b := ((z.control.continuous_C.sub z.control.continuous_convertedRate).mono a)
    |>.intervalIntegrable_of_Icc (μ:=volume) k
  have l := intervalIntegral.integral_mono_on k b (intervalIntegrable_const (c := -N))
    (fun _ h => (z.excess_rate (Icc_subset_Icc i.1 j.2 h)).le)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (t-s)] at l
  rw [z.control.excess_interval (a (left_mem_Icc.mpr k)) (a (right_mem_Icc.mpr k)) k]
  exact l

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
