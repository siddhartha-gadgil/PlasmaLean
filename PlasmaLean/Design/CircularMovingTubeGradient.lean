/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlatCollar

/-! # Physical gradient control by three collar derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

theorem box_opNorm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : BoxPoint →L[ℝ] E) :
    ‖L‖^2 ≤ 3 * (‖L (1,0)‖^2 + ‖L (0,(1,0))‖^2 + ‖L (0,(0,1))‖^2) := by
  let x : BoxPoint := (1,0)
  let y : BoxPoint := (0,(1,0))
  let z : BoxPoint := (0,(0,1))
  have op : ‖L‖ ≤ ‖L x‖ + ‖L y‖ + ‖L z‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro v
    have h : L v = v.1 • L x + v.2.1 • L y + v.2.2 • L z := by
      rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
      simp [x,y,z,Prod.smul_mk,Prod.mk_add_mk]
    rw [h,add_mul,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le v.2).trans (norm_snd_le v)) (norm_nonneg _)
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) op 2).trans ?_
  change _ ≤ 3 * (‖L x‖^2 + ‖L y‖^2 + ‖L z‖^2)
  nlinarith only [sq_nonneg (‖L x‖ - ‖L y‖), sq_nonneg (‖L y‖ - ‖L z‖),
    sq_nonneg (‖L z‖ - ‖L x‖)]

theorem CurvedFace.tube_gradient (i : CurvedFace) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ r : ℝ, |r| < δ → ∀ q ∈ angularCell,
      ∀ f : Space → ℝ, ContDiff ℝ 1 f →
        ‖_root_.gradient f (i.tube (r,q))‖^2 ≤ C *
          ((fderiv ℝ (f ∘ i.tube) (r,q) (1,0))^2 +
           (fderiv ℝ (f ∘ i.tube) (r,q) (0,(1,0)))^2 +
           (fderiv ℝ (f ∘ i.tube) (r,q) (0,(0,1)))^2) := by
  obtain ⟨δ,C,pd,pc,co⟩ := i.tube_coercive
  refine ⟨δ,C^2*3,pd,by positivity,?_⟩
  intro r hr q hq f cf
  have h := Persist.pull_gradient (i.tube_analytic i.normal_analytic (r,q) trivial).differentiableAt
    (cf.differentiable one_ne_zero _) (co r hr q hq)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  simpa only [Real.norm_eq_abs,sq_abs] using box_opNorm_sq (fderiv ℝ (f ∘ i.tube) (r,q))

end PlasmaLean.Circular.Construction.Flow.Persist
