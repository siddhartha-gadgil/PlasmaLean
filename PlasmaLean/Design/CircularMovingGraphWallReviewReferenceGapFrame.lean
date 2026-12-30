/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapLowest
public import PlasmaLean.Design.CircularMovingGraphAuditHalfSurface

/-! # A bounded analytic frame in the straight labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

open HalfAudit

private theorem wedge (u v : Plane) :
    |InvariantGraph.area u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs,
    ← Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul (norm_fst_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)

private theorem inverse {U V : Plane} {A : ℝ} (p : 0 ≤ A)
    (u : ‖U‖ ≤ A) (v : ‖V‖ ≤ A) (n : InvariantGraph.area U V ≠ 0)
    (r : |InvariantGraph.area U V|⁻¹ ≤ A) (a b : ℝ) :
    max ‖a‖ ‖b‖ ≤ 2 * A^2 * ‖a • U + b • V‖ := by
  let w := a • U + b • V
  have h (c : ℝ) (l : |c * InvariantGraph.area U V| ≤ 2 * A * ‖w‖) :
      ‖c‖ ≤ 2 * A^2 * ‖w‖ := by
    have d := mul_le_mul l r (by positivity) (by positivity)
    rw [abs_mul,mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr n),mul_one] at d
    exact (Real.norm_eq_abs _).trans_le (d.trans_eq (by ring))
  apply max_le
  · apply h
    rw [show a * InvariantGraph.area U V = InvariantGraph.area w V from by
      simp [w,InvariantGraph.area]; ring]
    apply (wedge w V).trans
    exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*‖w‖)).trans_eq (by ring)
  · apply h
    rw [show b * InvariantGraph.area U V = InvariantGraph.area U w from by
      simp [w,InvariantGraph.area]; ring]
    exact (wedge U w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num)) (norm_nonneg _))

theorem bounded_frame {U V : Plane → Plane}
    (cu : ContDiff ℝ 1 U) (cv : ContDiff ℝ 1 V)
    (per : ∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) → ∀ q, U (q+t) = U q ∧ V (q+t) = V q)
    (det : ∀ q, InvariantGraph.area (U q) (V q) ≠ 0) :
    ∃ B, BoundedFrame U V B := by
  let g := fun q => ‖U q‖ + ‖V q‖ + ‖fderiv ℝ U q‖ + ‖fderiv ℝ V q‖ +
    |InvariantGraph.area (U q) (V q)|⁻¹
  have co : Continuous (fun q => InvariantGraph.area (U q) (V q)) :=
    (cu.continuous.fst.mul cv.continuous.snd).sub (cu.continuous.snd.mul cv.continuous.fst)
  have cg : Continuous g :=
    ((((cu.continuous.norm.add cv.continuous.norm).add
      (cu.continuous_fderiv one_ne_zero).norm).add
      (cv.continuous_fderiv one_ne_zero).norm).add
      (co.abs.inv₀ (fun q => abs_ne_zero.mpr (det q))))
  have s (t : Plane) (h : t = (2*π,0) ∨ t = (0,2*π)) (z) : g (z+t) = g z := by
    have x : (fun q => U (q+t)) = U := funext fun q => (per t h q).1
    have y : (fun q => V (q+t)) = V := funext fun q => (per t h q).2
    unfold g
    rw [(per t h z).1,(per t h z).2,← fderiv_comp_add_right,x,← fderiv_comp_add_right,y]
  obtain ⟨A,p,b⟩ := periodic_scalar_bound cg
    (fun x y => by simpa using s (2*π,0) (Or.inl rfl) (x,y))
    (fun x y => by simpa using s (0,2*π) (Or.inr rfl) (x,y))
  have bounds (q) : ‖U q‖ ≤ A ∧ ‖V q‖ ≤ A ∧ ‖fderiv ℝ U q‖ ≤ A ∧
      ‖fderiv ℝ V q‖ ≤ A ∧ |InvariantGraph.area (U q) (V q)|⁻¹ ≤ A := by
    have m := (le_abs_self _).trans (b q)
    unfold g at m
    have n : 0 ≤ |InvariantGraph.area (U q) (V q)|⁻¹ := by positivity
    constructor
    · linarith only [m,n,norm_nonneg (V q),norm_nonneg (fderiv ℝ U q),norm_nonneg (fderiv ℝ V q)]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [m,n,norm_nonneg (U q),norm_nonneg (V q),
      norm_nonneg (fderiv ℝ U q),norm_nonneg (fderiv ℝ V q)]
  let B := max A (2*A^2)
  have ab : A ≤ B := le_max_left _ _
  refine ⟨B,cu,cv,per,fun q => ⟨(bounds q).1.trans ab,(bounds q).2.2.1.trans ab⟩,
    fun q => ⟨(bounds q).2.1.trans ab,(bounds q).2.2.2.1.trans ab⟩,?_⟩
  intro q a b
  have pa := (norm_nonneg _).trans (bounds q).1
  exact (inverse pa (bounds q).1 (bounds q).2.1 (det q) (bounds q).2.2.2.2 a b).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
