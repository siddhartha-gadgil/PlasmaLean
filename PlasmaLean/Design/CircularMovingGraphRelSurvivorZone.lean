/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorFrozen

/-! # Ten-second burn fractions in the two launch densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

open Selection

theorem burn_window (h : t ∈ Ioc 0 10) :
    0.01*N*2.549*(1-Real.exp (-0.043*t))/(2*0.043) ≤ 2*z.s.burn t ∧
    2*z.s.burn t < (0.01*N*t/2*2.607)/(1+0.01*N*t/2*2.607) := by
  have i := Ioc_subset_Icc_self h
  have p := z.density_positive
  have l := (z.strict_inverse h).2
  rw [mean_initial z.d] at l
  have pt := h.1
  have e := l.trans (add_lt_add_right
    (mul_lt_mul_of_pos_left (cut z.fit a.ht).1.2 (by positivity)) _)
  have f := (inv_lt_comm₀ (mass_pos z.d i) (by positivity)).mp e
  constructor
  case right =>
    rw [show 0.01*N*t/2*2.607/(1+0.01*N*t/2*2.607) =
      1-(1+0.01*N*t/2*2.607)⁻¹ by field_simp; ring]
    linarith only [f,z.fuel_mass i]
  replace h := i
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
  unfold B at l
  convert mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2) using 1
  · ring
  · rfl

theorem core_burn (x : Zone a c 1) : 2*x.s.burn 10 ∈ Icc 0.10358 0.115319 := by
  have h : (10:ℝ) ∈ Ioc 0 10 := by norm_num
  constructor
  · linarith only [x.burn_floor (Ioc_subset_Icc_self h)]
  exact (x.burn_window h).2.le.trans (by norm_num)

theorem shell_burn (y : Zone a c 0.9) : 2*y.s.burn 10 ∈ Icc 0.093222 0.104998 := by
  have h : (10:ℝ) ∈ Ioc 0 10 := by norm_num
  constructor
  · linarith only [y.burn_floor (Ioc_subset_Icc_self h)]
  exact (y.burn_window h).2.le.trans (by norm_num)

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
