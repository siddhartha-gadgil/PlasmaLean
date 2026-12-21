/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cosine substitution between turning points -/

public section
namespace PlasmaLean.Circular
open Set Real

theorem phase_mem {l r : ℝ} (hl : l < r) (u : ℝ) :
    (l+r)/2 - (r-l)/2 * Real.cos u ∈ Icc l r := by
  have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos u) (sub_nonneg.mpr hl.le)
  have hi := mul_le_mul_of_nonneg_left (Real.cos_le_one u) (sub_nonneg.mpr hl.le)
  constructor <;> linarith

theorem phase_integral {l r : ℝ} (hl : l < r) {g w : ℝ → ℝ}
    (cg : ContinuousOn g (Icc l r)) (cw : ContinuousOn w (Icc l r))
    (pos : ∀ x ∈ Icc l r, 0 < g x) :
    let h := (r-l)/2
    let t := fun u => (l+r)/2 - h*Real.cos u
    (∫ x in l..r, w x * Real.sqrt ((x-l)*(r-x)*g x)) =
      ∫ u in 0..Real.pi, h^2 * Real.sin u ^2 * w (t u) * Real.sqrt (g (t u)) := by
  intro h t
  let F := fun x => w x * Real.sqrt ((x-l)*(r-x)*g x)
  have cf : ContinuousOn F (Icc l r) := by
    unfold F
    exact cw.mul (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id) |>.mul cg))
  have dt (u : ℝ) (_ : u ∈ uIcc 0 π) : HasDerivAt t (h*sin u) u := by
    convert ((Real.hasDerivAt_cos u).const_mul h).const_sub ((l+r)/2) using 1
    ring
  have b : t '' (uIcc 0 π) ⊆ Icc l r := by
    rintro _ ⟨u,_,rfl⟩
    exact phase_mem hl u
  have eq := intervalIntegral.integral_comp_mul_deriv'
    (f' := fun u => h*sin u) dt (continuous_const.mul Real.continuous_sin).continuousOn (cf.mono b)
  have e₀ : t 0 = l := by simp [t,h]; ring
  have e₁ : t π = r := by simp [t,h]; ring
  rw [e₀,e₁] at eq
  refine eq.symm.trans (intervalIntegral.integral_congr ?_)
  intro u hu
  rw [uIcc_of_le Real.pi_pos.le] at hu
  have p : 0 ≤ h*sin u :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hl.le) (by norm_num)) (sin_nonneg_of_mem_Icc hu)
  have e : (t u-l)*(r-t u) = (h*sin u)^2 := by
    rw [mul_pow,Real.sin_sq]
    unfold t h
    ring
  simp only [Function.comp_apply,F,e,Real.sqrt_mul' _ (pos (t u) (phase_mem hl u)).le,
    Real.sqrt_sq p]
  ring

end PlasmaLean.Circular
