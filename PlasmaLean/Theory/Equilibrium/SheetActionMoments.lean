/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-!
# Weak pressure-action control for every smooth zero-current trace

In angles linearizing the inner magnetic field, write the change of closed
trace as a constant action plus an exact form. Subtract the linear action from
the jump equation. The directional derivative D of the periodic primitive
has zero mean, and twice D plus a nonnegative squared norm Q is constant.
Only a separate cohomological test requires the Diophantine hypothesis.
-/
public section
noncomputable section
namespace PlasmaLean.Equilibrium.SheetActionMoments

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- A constant Hamilton–Jacobi gap equals the total quadratic remainder
and bounds the mean absolute derivative of the primitive along the guide. -/
theorem action_derivative_bound [IsProbabilityMeasure ν] {D Q : X → ℝ} {gap : ℝ}
    (hD : Integrable D ν) (hQ : Integrable Q ν) (hzero : ∫ x, D x ∂ν = 0)
    (hpos : ∀ᵐ x ∂ν, 0 ≤ Q x) (heq : ∀ᵐ x ∂ν, 2 * D x + Q x = gap) :
    (∫ x, Q x ∂ν) = gap ∧ (∫ x, |D x| ∂ν) ≤ gap := by
  have hmean := integral_congr_ae heq
  rw [integral_add (hD.const_mul 2) hQ, integral_const_mul, hzero] at hmean
  have hmean' : (∫ x, Q x ∂ν) = gap := by simpa using hmean
  have hgap : 0 ≤ gap := hmean' ▸ integral_nonneg_of_ae hpos
  refine ⟨hmean', ?_⟩
  have hpt : ∀ᵐ x ∂ν, 2 * |D x| ≤ gap + Q x := by
    filter_upwards [hpos, heq] with x hq hx
    cases le_total 0 (D x) with
    | inl h => rw [abs_of_nonneg h]; linarith
    | inr h => rw [abs_of_nonpos h]; linarith
  have h := integral_mono_ae (hD.abs.const_mul 2) ((integrable_const gap).add hQ) hpt
  rw [integral_const_mul, integral_add' (integrable_const gap) hQ, hmean'] at h
  simp at h
  linarith

/-- Two periodic integrations by parts give the moment identity against a
bounded cohomological primitive v. The estimated moment is quadratic in the
action even on branches without any bound on their second derivatives. -/
theorem test_moment_error {D v : X → ℝ} {moment t M C : ℝ}
    (hD : Integrable D ν) (hvD : Integrable (fun x => v x * D x) ν)
    (hv : ∀ᵐ x ∂ν, |v x| ≤ C) (hC : 0 ≤ C)
    (hidentity : moment = ∫ x, v x * D x ∂ν)
    (hgap : ∫ x, |D x| ∂ν ≤ t ^ 2 * M) : |moment| ≤ C * (t ^ 2 * M) := by
  rw [hidentity]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, C * |D x| ∂ν :=
      integral_mono_ae hvD.abs (hD.abs.const_mul C) (hv.mono fun x hx => by
        change |v x * D x| ≤ C * |D x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hgap hC

/-- Positive and negative weighted tests force a zero on a connected patch.
Apply to the signed determinant of the two actual tangent traces. -/
theorem exists_zero_of_opposite_tests [TopologicalSpace X] [PreconnectedSpace X]
    {f wMinus wPlus : X → ℝ} (hf : Continuous f)
    (hm : ∀ᵐ x ∂ν, 0 ≤ wMinus x) (hp : ∀ᵐ x ∂ν, 0 ≤ wPlus x)
    (hneg : (∫ x, wMinus x * f x ∂ν) < 0) (hpos : 0 < ∫ x, wPlus x * f x ∂ν) :
    ∃ x, f x = 0 := by
  have ha : ∃ x, f x < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (integral_nonneg_of_ae (hm.mono fun x hx => mul_nonneg hx (hn x)))) hneg
  have hb : ∃ x, 0 < f x := by
    by_contra! hn
    exact (not_lt_of_ge (integral_nonpos_of_ae
      (hp.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos hx (hn x)))) hpos
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  exact intermediate_value_univ a b hf ⟨ha.le, hb.le⟩

end PlasmaLean.Equilibrium.SheetActionMoments
