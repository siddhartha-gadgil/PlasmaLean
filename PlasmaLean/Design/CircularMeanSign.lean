/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothReduced

/-! # A sign criterion for the mean determinant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

theorem sign_det {τ C₀ Z₀ P₀ d : ℝ} {C z : ℝ → ℝ}
    (fc : FourierData τ C C₀) (fz : FourierData τ (fun x => C x*z x) Z₀)
    (cc : Continuous C) (cz : Continuous z)
    (sign : ∀ x, 0 < τ*C x) (pos : ∀ x, 0 < P₀ + d*z x) :
    P₀*C₀+d*Z₀ ≠ 0 := by
  let f := fun x => τ * (P₀*C x + d*(C x*z x))
  have cf : Continuous f := by unfold f; fun_prop
  have hp (x) : 0 < f x := by
    unfold f
    convert mul_pos (sign x) (pos x) using 1
    ring
  have p := Real.two_pi_pos
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr p.le) cf.continuousOn
  have bound := intervalIntegral.integral_mono_on p.le
    (intervalIntegrable_const (c := f x)) (cf.intervalIntegrable _ _ (μ := volume)) (fun _ h => hx h)
  have h₁ := (continuous_const.mul cc : Continuous (fun t => P₀*C t)).intervalIntegrable
    (0:ℝ) (2*π) (μ := volume)
  have h₂ := (continuous_const.mul (cc.mul cz) : Continuous (fun t => d*(C t*z t))).intervalIntegrable
    (0:ℝ) (2*π) (μ := volume)
  unfold f at bound
  erw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,fc.integral,fz.integral] at bound
  intro hn
  have e := (mul_pos p (hp x)).trans_le bound
  rw [show τ * (P₀*(2*π*C₀) + d*(2*π*Z₀)) = τ*(2*π)*(P₀*C₀+d*Z₀) by ring,hn,mul_zero] at e
  exact lt_irrefl _ e

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
