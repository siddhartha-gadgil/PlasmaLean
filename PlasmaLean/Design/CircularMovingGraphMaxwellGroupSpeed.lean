/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

theorem lagrange (a b c : ℝ) (u v w : ℂ) :
    ‖a*v-b*u‖^2 + ‖b*w-c*v‖^2 + ‖c*u-a*w‖^2 ≤
      (a^2+b^2+c^2)*(‖u‖^2+‖v‖^2+‖w‖^2) := by
  refine (le_add_of_nonneg_right (sq_nonneg ‖(a:ℂ)*u+b*v+c*w‖)).trans_eq ?_
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem block_bound (ξ : Space) (v : Fiber) : ‖block ξ v‖ ≤ ‖ξ‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Real.norm_eq_abs,sq_abs]
  have a := lagrange (ξ 0) (ξ 1) (ξ 2) (v 3) (v 4) (v 5)
  have b := lagrange (ξ 0) (ξ 1) (ξ 2) (v 0) (v 1) (v 2)
  simp [block]
  rw [norm_sub_rev (↑(ξ 2) * v 1),norm_sub_rev (↑(ξ 0) * v 2),norm_sub_rev (↑(ξ 1) * v 0)]
  linarith

open scoped ContDiff

theorem block_cont : Continuous (fun p : Space × Fiber => block p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℂ)).comp
    (f := fun p : Space × Fiber => (block p.1 p.2).ofLp)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [block] <;> fun_prop

theorem mem_cut {χ : Space → ℝ} (c : Continuous χ) (k : HasCompactSupport χ) (u : State) :
    MemLp (fun x => χ x • u x) 2 volume := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c
  exact (Lp.memLp u).of_le_mul (c.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun x => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)))

theorem mem_grad {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ) (u : State) :
    MemLp (fun x => block (gradient χ x) (u x)) 2 volume := by
  have h := c.continuous_fderiv (by simp)
  obtain ⟨C,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous h
  have cg : Continuous (gradient χ) := (InnerProductSpace.toDual ℝ Space).symm.continuous.comp h
  refine (Lp.memLp u).of_le_mul (block_cont.comp_aestronglyMeasurable
    (cg.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))) (c:=C) ?_
  filter_upwards with x
  apply (block_bound _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((InnerProductSpace.toDual ℝ Space).symm.norm_map _).trans_le (b x)

theorem curls_mul (φ ψ : Test) {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ)
    (h : ∀ x, ψ x = χ x • φ x) (x : Space) :
    curls ψ x = χ x • curls φ x + block (gradient χ x) (φ x) := by
  have d (i : Fin 3) : component i ψ x = χ x • component i φ x +
      gradient χ x i • block (coord i) (φ x) := by
    rw [component_apply,component_apply,show ⇑ψ = χ • ⇑φ from funext h,DifferentiableAt.lineDeriv_eq_fderiv
      (((c.differentiable (by simp)).smul φ.differentiable).differentiableAt),
      fderiv_smul (c.differentiable (by simp) x) (φ.differentiable x),
      DifferentiableAt.lineDeriv_eq_fderiv (φ.differentiable x)]
    have e : fderiv ℝ χ x (coord i) = gradient χ x i := by
      rw [← inner_gradient_left]
      simp only [coord,EuclideanSpace.inner_single_right,one_mul,conj_trivial]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,e]
    exact (blockL (coord i) |>.restrictScalars ℝ).map_add _ _ |>.trans
      (congrArg₂ (· + ·) ((blockL (coord i) |>.restrictScalars ℝ).map_smul _ _)
        ((blockL (coord i) |>.restrictScalars ℝ).map_smul _ _))
  change component 0 ψ x + component 1 ψ x + component 2 ψ x =
    χ x • (component 0 φ x + component 1 φ x + component 2 φ x) + _
  rw [d,d,d,block_basis (gradient χ x),smul_add,smul_add]
  abel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
