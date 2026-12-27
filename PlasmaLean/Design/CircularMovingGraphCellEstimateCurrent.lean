/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellEstimateClose
public import PlasmaLean.Design.CircularMovingGraphBathCurrent

/-! # From strip moments to the normalized current in the pressure-cell estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

/-- Pointwise Cauchy product for the angular action, including vacuum. -/
theorem angular_cauchy {r ν p u : ℝ} (pv : 0 < ν) (pp : 0 ≤ p)
    (vac : p = 0 → u = 0) :
    (r*u)^2 ≤ (r^2/ν*p)*(2*ν*u^2/p) := by
  rcases pp.eq_or_lt with e|e
  · simp [vac e.symm]
  field_simp
  nlinarith [sq_nonneg (r*u)]

/-- The measure includes time, strip, and the normalization by device
volume. For OU take n proportional to the particle density, j the current
norm and J zero. For angular diffusion integrate also in the low-speed
radius, with n = r²p/ν and j = r‖u‖. J bounds the high-speed contribution. -/
theorem strip_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {n D j : X → ℝ} {α L C S R T H d I J : ℝ}
    (pa : 0 < α) (pl : 0 < L) (pc : 0 ≤ C) (ps : 0 ≤ S) (pr : 0 ≤ R)
    (ph : 0 ≤ H) (pd : 0 ≤ d)
    (hn : Integrable n μ) (hD : Integrable D μ)
    (pn : ∀ᵐ x ∂μ, 0 ≤ n x) (pD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (fish : ∀ᵐ x ∂μ, j x ^ 2 ≤ n x * D x)
    (action : (∫ x, D x ∂μ) ≤ d)
    (momentBound : (∫ x, n x ∂μ) ≤ C^2*S*(α+R^3*H))
    (fast : J ≤ C*T*(H+α))
    (split : I*(α*L) ≤ (∫ x, j x ∂μ) + J) :
    I ≤ stripExpression C S α L R T H d := by
  have h : (∫ x, j x ∂μ)^2 ≤ C^2*S*(α+R^3*H)*d :=
    (fisher_sq hn hD pn pD fish).trans
      (mul_le_mul momentBound action (integral_nonneg_of_ae pD) (by positivity))
  have b : (∫ x, j x ∂μ) ≤ C*Real.sqrt S*Real.sqrt (d*(α+R^3*H)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt ps,Real.sq_sqrt (by positivity)]
    linarith only [h]
  unfold stripExpression
  apply le_of_mul_le_mul_right _ (show 0 < α*L by positivity)
  rw [add_mul,mul_right_comm (_ / _) _ (α*L),div_mul_cancel₀ _ (by positivity),
    mul_right_comm (_ / _) _ (α*L),div_mul_cancel₀ _ (by positivity)]
  exact split.trans (add_le_add b fast)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
