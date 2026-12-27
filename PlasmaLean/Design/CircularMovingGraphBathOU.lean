/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBathCurrent
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Control of the velocity moment by Ornstein–Uhlenbeck dissipation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The velocity flux of the Ornstein–Uhlenbeck operator before taking its divergence. -/
def ouResidual (θ : ℝ) (f : E → ℝ) (v : E) := f v • v + θ • gradient f v

/-- No boundary contribution survives at infinite velocity for a differentiable
integrable density with integrable gradient. -/
theorem gradient_total (f : E → ℝ) (df : Differentiable ℝ f)
    (hf : Integrable f μ) (hg : Integrable (gradient f) μ) :
    (∫ v, gradient f v ∂μ) = 0 := by
  have eq (a : E) : ⟪a, ∫ v, gradient f v ∂μ⟫ = 0 := by
    have hd : Integrable (fun v => fderiv ℝ f v a) μ := by
      simp_rw [← inner_gradient_left,real_inner_comm a _]
      exact (innerSL ℝ a).integrable_comp hg
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := fun _ => (1:ℝ)) (g := f) (v := a)
      (by simp) (by simpa using hd) (by simpa using hf)
      (fun _ _ => differentiableAt_const _) (fun x _ => df x)
    change innerSL ℝ a (∫ v, gradient f v ∂μ) = 0
    rw [← (innerSL ℝ a).integral_comp_comm hg]
    change (∫ v, ⟪a, gradient f v⟫ ∂μ) = 0
    simp_rw [real_inner_comm _ a,inner_gradient_left]
    simpa using h
  exact inner_self_eq_zero.mp (eq _)

/-- Projected current bound. At a zero of f the full residual vanishes by
the first-order necessary condition for a minimum. -/
theorem ou_pair (θ : ℝ) (f : E → ℝ) (df : Differentiable ℝ f)
    (pf : ∀ v, 0 ≤ f v) (hf : Integrable f μ)
    (hj : Integrable (fun v => f v • v) μ) (hg : Integrable (gradient f) μ)
    (hD : Integrable (fun v => ‖ouResidual θ f v‖^2 / f v) μ) (a : E) :
    ⟪a, ∫ v, f v • v ∂μ⟫^2 ≤ ‖a‖^2 * (∫ v, f v ∂μ) *
      (∫ v, ‖ouResidual θ f v‖^2 / f v ∂μ) := by
  have hr : Integrable (ouResidual θ f) μ := hj.add (hg.smul θ)
  have eq : (∫ v, ouResidual θ f v ∂μ) = ∫ v, f v • v ∂μ := by
    unfold ouResidual
    rw [integral_add (g := fun v => θ • gradient f v) hj (hg.smul θ),integral_smul,gradient_total f df hf hg,smul_zero,add_zero]
  rw [← eq,← integral_const_mul (‖a‖^2)]
  change (innerSL ℝ a (∫ v, ouResidual θ f v ∂μ))^2 ≤ _
  rw [← (innerSL ℝ a).integral_comp_comm hr]
  refine fisher_sq (hf.const_mul _) hD (ae_of_all _ fun v =>
    mul_nonneg (sq_nonneg _) (pf v)) (ae_of_all _ fun v => div_nonneg (sq_nonneg _) (pf v)) ?_
  refine ae_of_all _ fun v => ?_
  change ⟪a, ouResidual θ f v⟫^2 ≤ ‖a‖^2 * f v * (‖ouResidual θ f v‖^2 / f v)
  rcases (pf v).eq_or_lt with h|h
  · have m : IsLocalMin f v := Filter.Eventually.of_forall fun y => h.symm.le.trans (pf y)
    have z : gradient f v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_gradient_left,m.fderiv_eq_zero]
      rfl
    simp [ouResidual,← h,z]
  rw [mul_assoc,mul_div_cancel₀ _ h.ne',← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Squared current is bounded by mass times velocity Fisher dissipation. -/
theorem ou_current (θ : ℝ) (f : E → ℝ) (df : Differentiable ℝ f)
    (pf : ∀ v, 0 ≤ f v) (hf : Integrable f μ)
    (hj : Integrable (fun v => f v • v) μ) (hg : Integrable (gradient f) μ)
    (hD : Integrable (fun v => ‖ouResidual θ f v‖^2 / f v) μ) :
    ‖∫ v, f v • v ∂μ‖^2 ≤ (∫ v, f v ∂μ) * (∫ v, ‖ouResidual θ f v‖^2 / f v ∂μ) := by
  let a := ∫ v, f v • v ∂μ
  by_cases z : a = 0
  · rw [show (∫ v, f v • v ∂μ) = 0 from z,norm_zero,zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (integral_nonneg pf) (integral_nonneg fun v =>
      div_nonneg (sq_nonneg _) (pf v))
  have h := ou_pair θ f df pf hf hj hg hD a
  rw [show (∫ v, f v • v ∂μ) = a from rfl,real_inner_self_eq_norm_sq,
    sq (‖a‖^2),mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
