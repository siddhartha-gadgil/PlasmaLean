/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMultiplier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A positive periodic gauge for the scalar multiplier equation -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real

/-- A constant term and Fourier modes with one summable divisor loss. -/
def FourierData (τ : ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ a : ℕ → ℂ, SummableWaves a ∧
    (Summable fun i : ℕ => cost τ (i+1)*‖a (i+1)‖) ∧ ∀ t, f t = m + series a t

theorem FourierData.solve {τ s r μ m : ℝ} {f : ℝ → ℝ} (data : FourierData τ f m)
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hμ : 1/4 ≤ μ) :
    ∃ V : ℝ → ℝ, Continuous V ∧ Function.Periodic V (2*π) ∧
      ∀ x, V (x+shift τ s r) - μ*V x = s^2*(f x - m) := by
  obtain ⟨a,ha,hw,eq⟩ := data
  obtain ⟨V,cv,pv,hv⟩ := solve_multiplier hf ht hs hμ a ha hw
  refine ⟨V,cv,pv,?_⟩
  intro x
  rw [eq,add_sub_cancel_left]
  exact (hv x).1

/-- Exponentiating a solution for the centered logarithm reduces a
positive multiplier to the exponential of its constant logarithmic term. -/
theorem FourierData.gauge {τ s r m : ℝ} {A : ℝ → ℝ}
    (data : FourierData τ (fun t => Real.log (A t) / s^2) m)
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hp : ∀ t, 0 < A t) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g (2*π) ∧
      (∀ t, 0 < g t) ∧ ∀ t, A t * g t = g (t+shift τ s r) * Real.exp (s^2*m) := by
  obtain ⟨V,cv,pv,hv⟩ := data.solve hf ht hs (show (1:ℝ)/4 ≤ 1 by norm_num)
  refine ⟨fun t => Real.exp (V t),cv.rexp,fun t => congrArg Real.exp (pv t),
    fun t => Real.exp_pos _,?_⟩
  intro t
  have he := hv t
  rw [one_mul,mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 hs)] at he
  have eq : Real.log (A t) + V t = V (t+shift τ s r) + s^2*m := by linarith
  rw [← Real.exp_add,← eq,Real.exp_add,Real.exp_log (hp t)]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
