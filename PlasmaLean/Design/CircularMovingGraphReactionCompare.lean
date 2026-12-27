/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.ODE.Gronwall.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of the fixed-duration comparison with reacting cells -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.Reaction

open MeasureTheory Set

/-- The coupled estimates for the interior discrepancy, electric amplitude, and
first-moment discrepancy. The two additive error terms can be set to zero. -/
theorem coupled_compare {D E M : ℝ → ℝ} {S A B C δ η r : ℝ}
    (pA : 0 ≤ A) (pB : 0 ≤ B) (pC : 0 ≤ C)
    (iD : IntegrableOn D (Icc 0 S)) (iE : IntegrableOn E (Icc 0 S))
    (iM : IntegrableOn M (Icc 0 S))
    (nn : ∀ t ∈ Icc 0 S, 0 ≤ D t ∧ 0 ≤ E t ∧ 0 ≤ M t)
    (hd : ∀ t ∈ Icc 0 S, D t ≤ δ + A * ∫ s in (0:ℝ)..t, D s + E s)
    (he : ∀ t ∈ Icc 0 S, E t ≤ η + B * ∫ s in (0:ℝ)..t, M s)
    (hm : ∀ t ∈ Icc 0 S, M t ≤ C * (r + D t + ∫ s in (0:ℝ)..t, E s))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    D t + E t + M t ≤ ((1+C)*δ + η + C*r) * Real.exp ((A+B+C*(A+1))*t) := by
  let Y := fun s => D s + E s + M s
  have iY : IntegrableOn Y (Icc 0 S) := (iD.add iE).add iM
  have h (u : ℝ) (hu : u ∈ Icc 0 S) :
      Y u ≤ (1+C)*δ + η + C*r + (A+B+C*(A+1)) * ∫ s in (0:ℝ)..u, Y s := by
    have cmp {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 S))
        (le : ∀ s ∈ Icc 0 S, f s ≤ Y s) :
        (∫ s in (0:ℝ)..u, f s) ≤ ∫ s in (0:ℝ)..u, Y s :=
      intervalIntegral.integral_mono_on hu.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr (hf.mono_set (Icc_subset_Icc_right hu.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr (iY.mono_set (Icc_subset_Icc_right hu.2)))
        (fun s hs => le s (Icc_subset_Icc_right hu.2 hs))
    have d := (hd u hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (cmp (f := fun s => D s + E s) (iD.add iE) fun s hs =>
        le_add_of_nonneg_right (nn s hs).2.2) pA))
    have e := (he u hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (cmp iM fun s hs => le_add_of_nonneg_left (add_nonneg
        (nn s hs).1 (nn s hs).2.1)) pB))
    have m := (hm u hu).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl d) (cmp iE fun s hs =>
        (le_add_of_nonneg_left (nn s hs).1).trans
          (le_add_of_nonneg_right (nn s hs).2.2))) pC)
    unfold Y at *
    linarith only [d,e,m]
  simpa only [sub_zero, Y] using TauCeti.le_mul_exp_of_le_add_mul_integral
    iY (show 0 ≤ A+B+C*(A+1) by positivity)
    (ae_restrict_of_forall_mem measurableSet_Icc h) ht (h t ht)

/-- With no forcing errors the boundary strip gives a uniform inverse-size rate. -/
theorem inverse_size {D E M : ℝ → ℝ} {S A B C L : ℝ}
    (pA : 0 ≤ A) (pB : 0 ≤ B) (pC : 0 ≤ C) (pL : 0 < L)
    (iD : IntegrableOn D (Icc 0 S)) (iE : IntegrableOn E (Icc 0 S))
    (iM : IntegrableOn M (Icc 0 S))
    (nn : ∀ t ∈ Icc 0 S, 0 ≤ D t ∧ 0 ≤ E t ∧ 0 ≤ M t)
    (hd : ∀ t ∈ Icc 0 S, D t ≤ A * ∫ s in (0:ℝ)..t, D s + E s)
    (he : ∀ t ∈ Icc 0 S, E t ≤ B * ∫ s in (0:ℝ)..t, M s)
    (hm : ∀ t ∈ Icc 0 S, M t ≤ C * (L⁻¹ + D t + ∫ s in (0:ℝ)..t, E s))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    D t + E t + M t ≤ C * Real.exp ((A+B+C*(A+1))*S) / L := by
  have h := coupled_compare (δ := 0) (η := 0) pA pB pC iD iE iM nn
    (by simpa only [zero_add]) (by simpa only [zero_add]) hm ht
  simp only [mul_zero, zero_add] at h
  refine h.trans ?_
  calc
    _ ≤ C * L⁻¹ * Real.exp ((A+B+C*(A+1))*S) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Transfer a strict absorbed gain margin under integrated absolute errors in
normalized output and input rates and a separate initial energy discrepancy. -/
theorem gain_transfer {F G H J : ℝ → ℝ} {S s s₀ ε δ η goal : ℝ}
    (pS : 0 ≤ S) (pg : 0 ≤ goal)
    (iF : IntervalIntegrable F volume 0 S) (iG : IntervalIntegrable G volume 0 S)
    (iH : IntervalIntegrable H volume 0 S) (iJ : IntervalIntegrable J volume 0 S)
    (fuel : (∫ t in (0:ℝ)..S, |F t - G t|) ≤ ε)
    (aux : (∫ t in (0:ℝ)..S, |H t - J t|) ≤ δ)
    (start : |s - s₀| ≤ η)
    (pos : δ + η < s₀ + ∫ t in (0:ℝ)..S, J t)
    (margin : goal * (s₀ + (∫ t in (0:ℝ)..S, J t) + δ + η) + ε <
      ∫ t in (0:ℝ)..S, G t) :
    0 < s + (∫ t in (0:ℝ)..S, H t) ∧
    goal < (∫ t in (0:ℝ)..S, F t) / (s + ∫ t in (0:ℝ)..S, H t) := by
  have a := (intervalIntegral.abs_integral_le_integral_abs pS).trans fuel
  have b := (intervalIntegral.abs_integral_le_integral_abs pS).trans aux
  rw [intervalIntegral.integral_sub iF iG, abs_le] at a
  rw [intervalIntegral.integral_sub iH iJ, abs_le] at b
  rw [abs_le] at start
  have hp : 0 < s + (∫ t in (0:ℝ)..S, H t) := by linarith
  refine ⟨hp, (lt_div_iff₀ hp).mpr ?_⟩
  have ub : s + (∫ t in (0:ℝ)..S, H t) ≤ s₀ + (∫ t in (0:ℝ)..S, J t) + δ + η := by
    linarith
  linarith only [mul_le_mul_of_nonneg_left ub pg, margin, a.1]

end PlasmaLean.Circular.Construction.Flow.Persist.Reaction
