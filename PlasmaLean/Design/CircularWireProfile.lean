/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Smooth radial regularization of the magnetic kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Real Filter Topology
open scoped ContDiff

/-- The enclosed current fraction increases smoothly from zero to one.
The field agrees with the singular kernel outside the chosen radius. -/
theorem wire_profile {r : ℝ} (hr : 0 < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹) ∧
    ∀ s, 0 ≤ s → 0 ≤ 3*f s + 2*s*deriv f s := by
  have h : 0 < r^2 := sq_pos_of_pos hr
  let a := fun s : ℝ => 2*s/r^2 - 1
  let g := smoothTransition ∘ a
  have cg : ContDiff ℝ ∞ g := smoothTransition.contDiff.comp (by unfold a; fun_prop)
  have mg : Monotone g := smoothTransition.monotone.comp (by
    intro x y e
    unfold a
    gcongr)
  let f := fun s : ℝ => g s * (Real.sqrt s ^ 3)⁻¹
  have zero (s : ℝ) (hs : s ≤ 0) : f =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds (show s < r^2/2 by linarith)] with t ht
    have e : a t ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ h).mpr (by linarith))
    simp [f,g,smoothTransition.zero_of_nonpos e]
  have cf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases hs : 0 < s
    · exact cg.contDiffAt.mul (((contDiffAt_id.sqrt hs.ne').pow 3).inv (by
        change Real.sqrt s ^ 3 ≠ 0
        positivity))
    · exact contDiffAt_const.congr_of_eventuallyEq (zero s (le_of_not_gt hs))
  refine ⟨f,cf,?_,?_⟩
  · intro s hs
    have e : 1 ≤ a s := by
      unfold a
      rw [le_sub_iff_add_le, le_div_iff₀ h]
      linarith
    simp [f,g,smoothTransition.one_of_one_le e]
  intro s hs
  by_cases hp : 0 < s
  · have d := (((hasDerivAt_id' s).sqrt hp.ne').pow 3).mul
      ((cf.differentiable (by simp) s).hasDerivAt)
    have e : (fun t => Real.sqrt t ^ 3 * f t) =ᶠ[𝓝 s] g := by
      filter_upwards [lt_mem_nhds hp] with t ht
      unfold f
      field_simp
    have ed := (d.congr_of_eventuallyEq e.symm).deriv
    have ne : 0 ≤ deriv g s := mg.deriv_nonneg
    rw [ed] at ne
    have sq := Real.sq_sqrt hs
    have sp := Real.sqrt_pos.mpr hp
    apply nonneg_of_mul_nonneg_right _ (show 0 < Real.sqrt s / 2 by positivity)
    convert ne using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    linear_combination -2 * (Real.sqrt s)^2 * deriv f s * sq
  · have e := zero s (le_of_not_gt hp)
    rw [e.eq_of_nhds,e.deriv_eq,deriv_const]
    simp

end PlasmaLean.Circular.CoilControl
