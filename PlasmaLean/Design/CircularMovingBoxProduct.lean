/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlatCollar

/-! # Multiplication by an angular weight on a flat collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields CoilControl

theorem box_product {r : Plane → ℝ} (cr : ContDiff ℝ 1 r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 1 (Function.uncurry F) →
    ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → ∀ p : BoxPoint, p.2 ∈ angularCell →
    (fderiv ℝ (fun x : BoxPoint => r x.2 * L (F x.1 x.2)) p (1,0))^2 +
    (fderiv ℝ (fun x : BoxPoint => r x.2 * L (F x.1 x.2)) p (0,1,0))^2 +
    (fderiv ℝ (fun x : BoxPoint => r x.2 * L (F x.1 x.2)) p (0,0,1))^2 ≤
      C * (‖fderiv ℝ (Function.uncurry F) p (1,0)‖^2 +
        ‖fderiv ℝ (Function.uncurry F) p (0,1,0)‖^2 +
        ‖fderiv ℝ (Function.uncurry F) p (0,0,1)‖^2 + ‖F p.1 p.2‖^2) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,ha⟩ := cp.exists_bound_of_continuousOn cr.continuous.continuousOn
  obtain ⟨B,hb⟩ := cp.exists_bound_of_continuousOn
    (cr.continuous_fderiv one_ne_zero).continuousOn
  let M := max A B
  refine ⟨6*M^2,by positivity,?_⟩
  intro F cf L hl p hp
  let u : BoxPoint → ℝ := r ∘ Prod.snd
  let v := L ∘ Function.uncurry F
  have du := ((cr.differentiable one_ne_zero p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt)
  have dv := L.hasFDerivAt.comp p (cf.differentiable one_ne_zero p).hasFDerivAt
  have hu : ‖u p‖ ≤ M := (ha _ hp).trans (le_max_left _ _)
  have hv : ‖v p‖ ≤ ‖F p.1 p.2‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  have pm := (norm_nonneg _).trans hu
  have bound (w : BoxPoint) (hw : ‖w.2‖ ≤ 1) :
      (fderiv ℝ (u*v) p w)^2 ≤
      2*M^2*(‖fderiv ℝ (Function.uncurry F) p w‖^2 + ‖F p.1 p.2‖^2) := by
    have bu : ‖fderiv ℝ u p w‖ ≤ M := by
      unfold u
      rw [du.fderiv]
      exact ((fderiv ℝ r p.2).le_opNorm w.2).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ((hb _ hp).trans (le_max_right _ _)))
    have bv : ‖fderiv ℝ v p w‖ ≤ ‖fderiv ℝ (Function.uncurry F) p w‖ := by
      unfold v
      rw [dv.fderiv]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
    rw [← sq_abs,← Real.norm_eq_abs,
      fderiv_mul (show DifferentiableAt ℝ u p from du.differentiableAt)
        (show DifferentiableAt ℝ v p from dv.differentiableAt),
      add_apply]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    simp only [smul_apply,norm_smul]
    apply (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul hu bv (norm_nonneg _) pm)
        (mul_le_mul hv bu (norm_nonneg _) (norm_nonneg _))) 2).trans
    nlinarith only [sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p w‖ - ‖F p.1 p.2‖*M)]
  apply (add_le_add (add_le_add (bound (1,0) (by simp))
    (bound (0,1,0) (by simp [Prod.norm_def]))) (bound (0,0,1) (by simp [Prod.norm_def]))).trans
  nlinarith only [sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (1,0)‖),
    sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (0,1,0)‖),
    sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (0,0,1)‖)]

end PlasmaLean.Circular.Construction.Flow.Persist
