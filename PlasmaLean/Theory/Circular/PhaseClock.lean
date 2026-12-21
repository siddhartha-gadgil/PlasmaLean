/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The inverse clock of a positive periodic weight -/

public section
namespace PlasmaLean.Circular
open Filter Set Real
open scoped Topology


theorem periodic_clock_integral {D : ℝ → ℝ} (cd : Continuous D) (pd : Function.Periodic D (2*π))
    (pos : ∀ x, 0 < D x) :
    ∃ (T : ℝ) (u : ℝ → ℝ), T = (∫ y in 0..2*π, D y) ∧ 0 < T ∧ u 0 = 0 ∧ StrictMono u ∧
      (∀ t, u (t+T) = u t+2*π) ∧ ∀ t, HasDerivAt u (D (u t))⁻¹ t := by
  let F := fun x => ∫ y in (0:ℝ)..x, D y
  have df (x : ℝ) : HasDerivAt F (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
      (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have mf : StrictMono F := strictMono_of_deriv_pos fun x => (df x).deriv.symm ▸ pos x
  have f0 : F 0 = 0 := by simp [F]
  let T := F (2*π)
  have pt : 0 < T := f0 ▸ mf two_pi_pos
  have shift (x : ℝ) : F (x+2*π) = F x + T := by
    have eq := intervalIntegral.integral_comp_add_right (a := 0) (b := x) D (2*π)
    simp only [pd _,zero_add] at eq
    rw [add_comm (F x)]
    unfold T F
    rw [eq,intervalIntegral.integral_add_adjacent_intervals
      (cd.intervalIntegrable ..) (cd.intervalIntegrable ..)]
  have per : Function.Periodic (fun x => F x - x/(2*π)*T) (2*π) := by
    intro x
    dsimp only
    rw [shift,add_div,div_self two_pi_pos.ne']
    ring
  have turns (n : ℤ) : F (n • (2*π)) = n • T := by
    have h := per.zsmul_eq n
    rw [f0,zero_div,zero_mul,sub_zero,sub_eq_zero,zsmul_eq_mul,
      mul_div_cancel_right₀ _ two_pi_pos.ne'] at h
    simpa only [zsmul_eq_mul] using h
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico pt y 0
    rw [zero_add] at h
    have b : y ∈ Icc (F (n • (2*π))) (F ((n+1) • (2*π))) := by
      rw [turns,turns,add_smul,one_smul]
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc
      (mf.le_iff_le.mp (b.1.trans b.2)) cf.continuousOn b
    exact ⟨x,hx⟩
  let e := mf.orderIsoOfSurjective F surj
  have inv (x : ℝ) : F (e.symm x) = x := e.apply_symm_apply x
  refine ⟨T,e.symm,rfl,pt,mf.injective ((inv 0).trans f0.symm),e.symm.strictMono,?_,?_⟩
  · intro t
    apply mf.injective
    rw [inv,shift,inv]
  · intro t
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (df _)
      (pos _).ne' (Eventually.of_forall inv)

theorem periodic_clock {D : ℝ → ℝ} (cd : Continuous D) (pd : Function.Periodic D (2*π))
    (pos : ∀ x, 0 < D x) :
    ∃ (T : ℝ) (u : ℝ → ℝ), 0 < T ∧ u 0 = 0 ∧ StrictMono u ∧
      (∀ t, u (t+T) = u t+2*π) ∧ ∀ t, HasDerivAt u (D (u t))⁻¹ t := by
  obtain ⟨T,u,_,rest⟩ := periodic_clock_integral cd pd pos
  exact ⟨T,u,rest⟩

end PlasmaLean.Circular
