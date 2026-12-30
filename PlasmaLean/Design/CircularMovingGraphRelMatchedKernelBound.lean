/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelJet

/-! # Relative estimates on every derivative in a mollifier tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q f : E → ℝ}

namespace Mollifier

variable {s t : ℝ} {K : Set E}

/-- An inverse power at any smaller argument can be traded for the
same power of the inverse tail depth, without weakening the exponential. -/
theorem monomial (h : s ∈ Ioc (0:ℝ) 1) (p : 0 < t) (l : t ≤ s*(2-s)) (n : ℕ) :
    t⁻¹ ^ n * expNegInvGlue t * s ^ n ≤ (n.factorial * Real.exp 1) * tail s := by
  have e := inv_anti₀ p l
  have u : 0 ≤ t⁻¹ - (s*(2-s))⁻¹ := sub_nonneg.mpr e
  have v : t⁻¹ * s ≤ 1 + (t⁻¹ - (s*(2-s))⁻¹) := by
    nlinarith [(inv_scale_tail h).2,mul_le_mul_of_nonneg_left h.2 u]
  have b := Real.pow_div_factorial_le_exp (1 + (t⁻¹ - (s*(2-s))⁻¹)) (by positivity) n
  have a := (pow_le_pow_left₀ (mul_nonneg (by positivity) h.1.le) v n).trans
    ((div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp b)
  rw [mul_right_comm,← mul_pow]
  apply (mul_le_mul_of_nonneg_right a (expNegInvGlue.nonneg t)).trans
  rw [expNegInvGlue,ite_eq_right p.not_ge,tail,mul_comm _ (n.factorial:ℝ),mul_assoc,← Real.exp_add,
    mul_assoc,← Real.exp_add]
  ring_nf
  exact le_rfl

def Estimate (Q : E → ℝ) (K : Set E) (f : E → ℝ) :=
  ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ s ∈ Ioc (0:ℝ) 1,
    Q x ≤ s*(2-s) → ‖f x‖ * s^n ≤ C * tail s

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Estimate.add {g : E → ℝ} (u : Estimate Q K f) (v : Estimate Q K g) :
    Estimate Q K (fun x => f x + g x) := by
  obtain ⟨n,C,_,a⟩ := u
  obtain ⟨m,D,_,b⟩ := v
  refine ⟨n+m,C+D,by positivity,?_⟩
  intro x hx r h e
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg h.1.le _)).trans
  rw [add_mul,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.1.le h.2 (Nat.le_add_right _ _)) (norm_nonneg _)).trans
      (a x hx r h e)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.1.le h.2 (Nat.le_add_left _ _)) (norm_nonneg _)).trans
      (b x hx r h e))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem estimate_polynomial (Q : E → ℝ) (K : Set E) (p : Polynomial ℝ) :
    Estimate Q K (fun x => p.eval (Q x)⁻¹ * expNegInvGlue (Q x)) := by
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    simp only [Polynomial.eval_add,add_mul]
    exact i.add j
  | monomial n a =>
    refine ⟨n,(|a|+1)*(n.factorial * Real.exp 1),by positivity,?_⟩
    intro x _ r h e
    dsimp only
    rcases le_or_gt (Q x) 0 with t|t
    · rw [expNegInvGlue.zero_of_nonpos t,mul_zero,norm_zero,zero_mul]
      have := tail_pos r
      positivity
    rw [Polynomial.eval_monomial,mul_assoc,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _)),mul_assoc |a|,mul_assoc (|a|+1)]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (monomial h t e n)
      (mul_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _)) (pow_nonneg h.1.le _))
      (by positivity)

theorem Weighted.estimate (b : Weighted Q f) (k : IsCompact K) :
    Estimate Q K f := by
  induction b with
  | atom p => exact estimate_polynomial Q K p
  | add _ _ i j => exact i.add j
  | @mul a g c _ i =>
    obtain ⟨n,C,_,h⟩ := i
    obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn c.continuous.continuousOn
    refine ⟨n,(|M|+1)*C,by positivity,?_⟩
    intro x hx r p e
    rw [norm_mul,mul_assoc,mul_assoc]
    exact mul_le_mul ((m x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
      (h x hx r p e) (mul_nonneg (norm_nonneg _) (pow_nonneg p.1.le _)) (by positivity)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
