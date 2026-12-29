/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfFrame

/-! # Uniform C¹ control of the inverse without an extra frame hypothesis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

def price (B : ℝ) := B + 2 * B^3

variable {B : ℝ} {d : Plane}

private theorem relation (u : BoundedFrame U V B)
    (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s)
    (eq : ∀ q, r q • U q + s q • V q = d) (q w : Plane) :
    fderiv ℝ r q w • U q + fderiv ℝ s q w • V q =
    -(r q • fderiv ℝ U q w + s q • fderiv ℝ V q w) := by
  have h : r • U + s • V = fun _ => d := funext eq
  have t := congrArg (fun L : Plane → Plane => fderiv ℝ L q w) h
  have a := cr.differentiable one_ne_zero q
  have b := cs.differentiable one_ne_zero q
  have x := u.cu.differentiable one_ne_zero q
  have y := u.cv.differentiable one_ne_zero q
  rw [fderiv_add (a.smul x) (b.smul y),fderiv_smul a x,fderiv_smul b y,
    fderiv_const_apply] at t
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,zero_apply] at t
  apply eq_neg_of_add_eq_zero_left
  rw [← t]
  abel

theorem BoundedFrame.solve (u : BoundedFrame U V B) (hd : ‖d‖ ≤ 1) :
    ∃ r s : Label, C1 r (price B) ∧ C1 s (price B) ∧
      ∀ q, r q • U q + s q • V q = d := by
  obtain ⟨r,s,cr,pr,cs,ps,eq⟩ := u.inverse d
  have bp := u.nonneg
  have hm : B ≤ price B := le_add_of_nonneg_right (by positivity)
  have coef (q) : max ‖r q‖ ‖s q‖ ≤ B :=
    (u.inv q _ _).trans (by rw [eq]; exact mul_le_of_le_one_right bp hd)
  have der (q w : Plane) : max ‖fderiv ℝ r q w‖ ‖fderiv ℝ s q w‖ ≤ price B * ‖w‖ := by
    apply (u.inv q _ _).trans
    rw [relation u cr cs eq,norm_neg]
    have piece (a : ℝ) (F : Plane → Plane) (ha : ‖a‖ ≤ B) (hf : ‖fderiv ℝ F q‖ ≤ B) :
        ‖a • fderiv ℝ F q w‖ ≤ B * (B * ‖w‖) := by
      rw [norm_smul]
      exact mul_le_mul ha (((fderiv ℝ F q).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) (norm_nonneg _) bp
    have t := (norm_add_le _ _).trans
      (add_le_add (piece _ U (le_trans (le_max_left _ _) (coef q)) (u.u q).2)
        (piece _ V (le_trans (le_max_right _ _) (coef q)) (u.v q).2))
    refine (mul_le_mul_of_nonneg_left t bp).trans ?_
    unfold price
    linarith only [mul_nonneg bp (norm_nonneg w)]
  refine ⟨r,s,⟨cr,pr,?_⟩,⟨cs,ps,?_⟩,eq⟩
  · intro q _
    exact ⟨(le_max_left _ _).trans ((coef q).trans hm),
      ContinuousLinearMap.opNorm_le_bound _ (bp.trans hm)
        fun w => (le_max_left _ _).trans (der q w)⟩
  · intro q _
    exact ⟨(le_max_right _ _).trans ((coef q).trans hm),
      ContinuousLinearMap.opNorm_le_bound _ (bp.trans hm)
        fun w => (le_max_right _ _).trans (der q w)⟩

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
