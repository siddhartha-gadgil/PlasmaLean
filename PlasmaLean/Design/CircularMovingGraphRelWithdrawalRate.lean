/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalIdentity

/-! # Density dependence of the event clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

include z in
theorem density_positive : 0 < N := lt_of_lt_of_le (by norm_num) z.density.1

theorem rate_initial_scaled :
    z.control.r.rate 0 ∈ Ioo (0.0063725*N) (0.00652*N) := by
  change eventRate _ _ _ _ _ _ _ ∈ _
  simp only [eventRate,z.d.init₁,z.d.init₂,mul_one]
  obtain ⟨m,p⟩ := (cut z.fit a.ht).1
  have l := mul_lt_mul_of_pos_left m z.density_positive
  have h := mul_lt_mul_of_pos_left p z.density_positive
  constructor <;> linarith only [l,h,z.density_positive]

theorem rate_scaled (h : t ∈ Icc 0 10) :
    z.control.r.rate t ∈ Ioo (0.0063725*N*Real.exp (-0.043*t)) (0.00652*N) := by
  have b := left_mem_Icc.mpr z.d.duration.1
  have j := rate_support z.d b h
  rw [sub_zero] at j
  refine ⟨lt_of_lt_of_le ?_ j,lt_of_le_of_lt
    (rate_compare z.d le_rfl b h h.1).1 z.rate_initial_scaled.2⟩
  rw [mul_comm]
  have e := mul_le_mul_of_nonneg_left (hazard_lt z.fit a.ht z.d).le h.1
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Real.exp_le_exp.mpr (by linarith only [e]))
    z.rate_initial_scaled.1 (mul_nonneg (by norm_num) z.density_positive.le) (Real.exp_pos _)

theorem burn_cap (h : t ∈ Icc 0 10) : z.s.burn t ≤ 0.00652*N*t := by
  rw [z.s.events h]
  have i := Control.usable h z.control.r.cR
  have e := intervalIntegral.integral_mono_on h.1 i (intervalIntegrable_const (c := 0.00652*N))
    (fun s hs => (z.rate_scaled (Icc_subset_Icc_right h.2 hs)).2.le)
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at e

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
