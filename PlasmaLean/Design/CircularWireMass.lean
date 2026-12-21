/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireProfile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Radial normalization of the smoothed wire current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Real Filter Topology
open scoped ContDiff

/-- With the kernel factor 1/(4π), integration over angles leaves the radial
integral below. The enclosed unit mass follows from the exterior value alone. -/
theorem wire_mass {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (cf : ContDiff ℝ ∞ f)
    (out : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹) :
    (∫ t in (0 : ℝ)..r, t^2 * (3*f (t^2) + 2*t^2*deriv f (t^2))) = 1 := by
  have d (t : ℝ) : HasDerivAt (fun u => u^3 * f (u^2))
      (t^2 * (3*f (t^2) + 2*t^2*deriv f (t^2))) t := by
    have df := (cf.differentiable (by simp) (t^2)).hasDerivAt
    convert ((hasDerivAt_id' t).pow 3).mul (HasDerivAt.comp t (h := fun x : ℝ => x^2) df ((hasDerivAt_id' t).pow 2)) using 1
    · rfl
    simp only [Pi.pow_apply, Nat.cast_ofNat,Function.comp_apply]
    ring
  have dc := cf.continuous_deriv (by simp)
  have c := cf.continuous
  have integrable : Continuous (fun t => t^2 * (3*f (t^2) + 2*t^2*deriv f (t^2))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (integrable.intervalIntegrable _ _), out _ le_rfl, Real.sqrt_sq hr.le]
  simp [hr.ne']

theorem wire_out {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (cf : ContDiff ℝ ∞ f)
    (out : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹)
    {s : ℝ} (hs : r^2 ≤ s) : 3*f s + 2*s*deriv f s = 0 := by
  have hp := (sq_pos_of_pos hr).trans_le hs
  have d := (((hasDerivAt_id' s).sqrt hp.ne').pow 3).mul
      ((cf.differentiable (by simp) s).hasDerivAt)
  have e : (fun t => Real.sqrt t ^ 3 * f t) =ᶠ[𝓝[Set.Ici s] s] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hs.trans (show s ≤ t from ht)
    have p := (sq_pos_of_pos hr).trans_le h
    rw [out _ h, mul_inv_cancel₀ (by positivity)]
  have z := (d.hasDerivWithinAt.congr_of_eventuallyEq e.symm
    (e.eq_of_nhdsWithin (Set.self_mem_Ici)).symm).derivWithin
    (uniqueDiffWithinAt_Ici s)
  rw [show (fun _ : ℝ => (1:ℝ)) = Function.const ℝ 1 from rfl, derivWithin_const, Pi.zero_apply] at z
  have sq := Real.sq_sqrt hp.le
  have sp := Real.sqrt_pos.mpr hp
  apply mul_left_cancel₀ (show Real.sqrt s / 2 ≠ 0 by positivity)
  rw [mul_zero, z]
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  linear_combination -2 * (Real.sqrt s)^2 * deriv f s * sq

end PlasmaLean.Circular.CoilControl
