/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PeriodicBounce

/-! # Physical bounce periods bounded by the phase clock -/

@[expose] public section
namespace PlasmaLean.Circular
open Set Real

def PeriodBound (f w : ℝ → ℝ) (l r P : ℝ) : Prop :=
  ∃ (T τ : ℝ) (q v : ℝ → ℝ), 0 < τ ∧ τ < T ∧ T ≤ P ∧
    Function.Periodic q T ∧ Function.Periodic v T ∧
    q 0 = l ∧ v 0 = 0 ∧ q τ = r ∧ v τ = 0 ∧
    (∀ t ∈ Ioo 0 τ, 0 < v t) ∧ (∀ t ∈ Ioo τ T, v t < 0) ∧
    ∀ t, q t ∈ Icc l r ∧ 0 < w (q t) ∧ v t^2/2 = f (q t) ∧
      HasDerivAt q (v t / w (q t)) t ∧ HasDerivAt v (deriv f (q t)/w (q t)) t

theorem bounded_bounce {l r M : ℝ} {g w f : ℝ → ℝ} (lt : l < r)
    (eq : ∀ x, f x = (x-l)*(r-x)*g x) (cg : ∀ x ∈ Icc l r, DifferentiableAt ℝ g x)
    (pg : ∀ x ∈ Icc l r, 0 < g x) (cw : ContinuousOn w (Icc l r))
    (pw : ∀ x ∈ Icc l r, 0 < w x)
    (hclock : ∀ u ∈ Icc 0 (2*π), phaseClock l r g w u ≤ M) :
    PeriodBound f w l r (2*π*M) := by
  obtain ⟨T,τ,q,v,left,right,time,rest⟩ := periodic_bounce_integral lt eq cg pg cw pw
  refine ⟨T,τ,q,v,left,right,?_,rest⟩
  have dc : Continuous (phaseClock l r g w) := by
    have h : ContinuousOn g (Icc l r) := fun x hx => (cg x hx).continuousAt.continuousWithinAt
    have ac : Continuous (phaseAngle l r) := by unfold phaseAngle; fun_prop
    have co := h.comp_continuous ac (phase_mem lt)
    exact (cw.comp_continuous ac (phase_mem lt)).div
      (Real.continuous_sqrt.comp (continuous_const.mul co)) fun t =>
        (sqrt_pos.mpr (mul_pos (by norm_num) (pg _ (phase_mem lt t)))).ne'
  rw [time]
  have b := intervalIntegral.integral_mono_on two_pi_pos.le
    (dc.intervalIntegrable _ _ (μ := MeasureTheory.volume)) intervalIntegrable_const hclock
  simpa [smul_eq_mul] using b

theorem PeriodBound.periodic {f w : ℝ → ℝ} {l r P : ℝ}
    (h : PeriodBound f w l r P) : PeriodicBounce f w l r := by
  obtain ⟨T,τ,q,v,left,right,_,rest⟩ := h
  exact ⟨T,τ,q,v,left,right,rest⟩

end PlasmaLean.Circular
