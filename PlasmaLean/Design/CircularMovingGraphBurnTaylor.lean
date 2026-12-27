/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationAverage

import Mathlib.Analysis.Calculus.TaylorIntegral

/-! # Gaussian correlation at small rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff


theorem standard_even_moment (n : ℕ) :
    Integrable (fun x => (‖x‖^n)^2) standard := by
  unfold standard
  rw [integrable_withDensity_iff_integrable_smul' (by unfold gasMax; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gasMax_pos zero_lt_one _).le,smul_eq_mul]
  have h : (0:ℝ) < 1/2 := by norm_num
  refine ((gasMax_int h).const_mul (gasZ (1/2) * 2^n * (n.factorial:ℝ) /
    gasZ 1)).mono' (by unfold gasMax; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gasMax_pos zero_lt_one _).le (sq_nonneg _))]
  have a := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ ‖x‖^2/2) n
  rw [div_pow,← pow_mul,mul_comm 2 n,pow_mul] at a
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (-1*‖x‖^2)).le
  rw [← Real.exp_add,show -1*‖x‖^2+‖x‖^2/2 = -(1/2)*‖x‖^2 by ring] at b
  have p := gasZ_pos h
  have q := gasZ_pos zero_lt_one
  unfold gasMax
  field_simp at b ⊢
  linarith

variable {f : Space → ℝ}

theorem standard_weighted (c : Measurable f)
    (sf : Integrable (fun x => f x ^ 2) standard) (n : ℕ) :
    Integrable (fun x => ‖f x‖ * ‖x‖^n) standard := by
  refine (sf.add (standard_even_moment n)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_mul,abs_abs,abs_of_nonneg (pow_nonneg
    (norm_nonneg x) n)]
  nlinarith [sq_nonneg (|f x| - ‖x‖^n),sq_abs (f x),sq_nonneg (f x),sq_nonneg (‖x‖^n)]

def DiagonalZero (f : Space → ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) ℝ,
    (∫ x, f x * A (fun _ => x) ∂standard) = 0

theorem diagonal_int (c : Measurable f)
    (sf : Integrable (fun x => f x ^ 2) standard) {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) ℝ) :
    Integrable (fun x => f x * A (fun _ => x)) standard := by
  refine ((standard_weighted c sf j).mul_const ‖A‖).mono'
    (c.mul (A.cont.measurable.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_mul,mul_assoc,mul_comm (‖x‖^j)]
  exact mul_le_mul_of_nonneg_left (by simpa using A.le_opNorm (fun _ => x)) (norm_nonneg _)


def jetTerm (f : Space → ℝ) (w : Space) (t : ℝ) (j : ℕ) (x : Space) :=
  (j.factorial : ℝ)⁻¹ * t^j * iteratedFDeriv ℝ j f w (fun _ => x)

variable {n : ℕ} {C t : ℝ}

theorem jet_estimate (c : ContDiff ℝ ((n:ℕ∞ω)+1) f)
    (bd : ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ C) (ht : 0 ≤ t) (w x : Space) :
    ‖f (t • x + w) - ∑ j ∈ Finset.range (n+1), jetTerm f w t j x‖ ≤
      (n.factorial:ℝ)⁻¹ * (C*(t*‖x‖)^(n+1)) := by
  rw [add_comm (t • x),map_add_eq_sum_add_integral_iteratedFDeriv
    (n:=n) (fun _ _ => c.contDiffAt)]
  have eq (j : ℕ) :
      (j.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ j f w (fun _ => t • x) = jetTerm f w t j x := by
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [jetTerm,mul_assoc]
  simp_rw [eq]
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=C*(t*‖x‖)^(n+1)) ?_) (by simp)
  intro r hr
  rw [uIoc_of_le zero_le_one] at hr
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr.2) _)]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr hr.2) (by linarith [hr.1]))) ?_
  refine le_trans ((iteratedFDeriv ℝ (n+1) f _).le_opNorm _) ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (bd _) (by positivity)

theorem jet_average (c : ContDiff ℝ ((n:ℕ∞ω)+1) f)
    (sf : Integrable (fun x => f x ^ 2) standard)
    (bd : ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ C) (orth : DiagonalZero f (n+1))
    (ht : 0 ≤ t) (w : Space) :
    ‖∫ x, f x * f (t • x + w) ∂standard‖ ≤
      ((n.factorial:ℝ)⁻¹ * C * (∫ x, ‖f x‖ * ‖x‖^(n+1) ∂standard)) * t^(n+1) := by
  let F := fun x => f x * f (t • x + w)
  by_cases h : Integrable F standard
  · let P := fun j x => f x * jetTerm f w t j x
    have ip (j) : Integrable (P j) standard ∧
        (j < n+1 → (∫ x, P j x ∂standard) = 0) := by
      have e : P j = fun x => (j.factorial:ℝ)⁻¹ * t^j *
          (f x * iteratedFDeriv ℝ j f w (fun _ => x)) := by
        funext x
        unfold P jetTerm
        ring
      rw [e]
      refine ⟨(diagonal_int c.continuous.measurable sf _).const_mul _,fun hj => ?_⟩
      rw [integral_const_mul,orth j hj,mul_zero]
    have iz : (∫ x, ∑ j ∈ Finset.range (n+1), P j x ∂standard) = 0 := by
      rw [integral_finsetSum _ (fun j _ => (ip j).1)]
      exact Finset.sum_eq_zero fun j hj => (ip j).2 (Finset.mem_range.mp hj)
    change ‖∫ x, F x ∂standard‖ ≤ _
    rw [← sub_zero (∫ x, F x ∂standard),← iz,
      ← integral_sub h (integrable_finsetSum _ (fun j _ => (ip j).1))]
    refine le_trans (norm_integral_le_of_norm_le
      ((standard_weighted c.continuous.measurable sf (n+1)).const_mul
        ((n.factorial:ℝ)⁻¹*C*t^(n+1))) ?_) ?_
    · filter_upwards with x
      simp only [F,P,← Finset.mul_sum,← mul_sub,norm_mul]
      convert mul_le_mul_of_nonneg_left (jet_estimate c bd ht w x) (norm_nonneg (f x)) using 1
      rw [mul_pow]
      ring
    · rw [integral_const_mul]
      exact le_of_eq (by ring)
  · change ‖∫ x, F x ∂standard‖ ≤ _
    rw [integral_undef h,norm_zero]
    have pc := (norm_nonneg _).trans (bd 0)
    have z : 0 ≤ ∫ x, ‖f x‖ * ‖x‖^(n+1) ∂standard := integral_nonneg fun _ => by positivity
    positivity


/-- A diagonal cancellation at each lower degree gains the corresponding
order of vanishing of the Gaussian correlation. -/
theorem correlation_taylor (n : ℕ) (c : ContDiff ℝ ((n:ℕ∞ω)+1) f)
    (sf : Integrable (fun x => f x ^ 2) standard)
    (bd : ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ C) (orth : DiagonalZero f (n+1)) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, |correlation f t| ≤ M*t^(n+1) := by
  refine ⟨(n.factorial:ℝ)⁻¹*C*(∫ x, ‖f x‖*‖x‖^(n+1) ∂standard),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht hi
  have p : 0 ≤ t := (show (0:ℝ)<t from ht).le
  have q : t^2 ≤ 1 := by nlinarith [show t < 1 from hi]
  have i := mix_integrable c.continuous.measurable sf c.continuous.measurable sf q
  unfold correlation
  rw [← Real.norm_eq_abs,integral_integral_swap
    (f:=fun x y => f x*f (t • x + Real.sqrt (1-t^2) • y)) i]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=standard) (f:=fun y => ∫ x, f x*f (t • x + Real.sqrt (1-t^2) • y) ∂standard)
    (ae_of_all _ fun y => jet_average c sf bd orth p (Real.sqrt (1-t^2) • y))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
