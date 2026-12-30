/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfDual

/-! # Area density bounds and uniform frame estimates in the fixed labels -/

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

structure Geometry (i : CurvedFace) (A : ℝ) : Prop where
  one : 1 ≤ A
  val : ∀ q, ‖i.area q‖ ≤ A
  der : ∀ q, ‖fderiv ℝ i.area q‖ ≤ A
  inv : ∀ q, (i.area q)⁻¹ ≤ A

theorem geometry (i : CurvedFace) : ∃ A, Geometry i A := by
  let g := fun q => ‖i.area q‖ + ‖fderiv ℝ i.area q‖ + (i.area q)⁻¹
  have ci : ContDiff ℝ 1 i.area := i.area_smooth
  have p (q) : 0 < i.area q := jac_positive i.toClockFace q
  have cg : Continuous g :=
    (ci.continuous.norm.add (ci.continuous_fderiv one_ne_zero).norm).add
      (ci.continuous.inv₀ (fun q => (p q).ne'))
  have per (v : Plane) (h : ∀ z, i.area (z + v) = i.area z) (z) : g (z+v) = g z := by
    unfold g
    rw [h,← fderiv_comp_add_right,funext h]
  obtain ⟨A,_,bd⟩ := periodic_scalar_bound cg
    (fun x y => by simpa using (per (2*π,0)
      (fun ⟨u,v⟩ => by simp [i.area_periodic.first]) (x,y)))
    (fun x y => by simpa using (per (0,2*π)
      (fun ⟨u,v⟩ => by simp [i.area_periodic.second]) (x,y)))
  have b (q) : g q ≤ max 1 A := (le_abs_self _).trans ((bd q).trans (le_max_right _ _))
  refine ⟨max 1 A,le_max_left _ _,?_,?_,?_⟩
  all_goals
    intro q
    apply le_trans _ (b q)
    unfold g
    linarith only [norm_nonneg (i.area q),norm_nonneg (fderiv ℝ i.area q),
      inv_pos.mpr (p q)]

variable {i : CurvedFace} {A B : ℝ}

theorem Geometry.nonneg (g : Geometry i A) : 0 ≤ A := zero_le_one.trans g.one

theorem Geometry.mass (g : Geometry i A) (h : Square f) :
    WallL2.mass f ≤ A * weightedRow i f f := by
  have h₁ : Square (i.area*f) :=
    (mem (i.area_smooth (n:=1)).continuous ∞).mul (r:=2) h
  unfold WallL2.mass weightedRow
  rw [← integral_const_mul]
  refine integral_mono (by simp only [sq]; exact h.integrable_mul h)
    ((h₁.integrable_mul h).const_mul A) (fun q => ?_)
  have p : 0 < i.area q := jac_positive i.toClockFace q
  have e := (inv_le_iff_one_le_mul₀ p).mp (g.inv q)
  nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (f q))]

theorem Geometry.control (g : Geometry i A) (h : BoundedFrame U V B) :
    BoundedFrame (i.area • U) (i.area • V) (2*A*B) := by
  have pa := g.nonneg
  have pb := h.nonneg
  have ci : ContDiff ℝ 1 i.area := i.area_smooth
  have pa' (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π)) (q : Plane) :
      i.area (q+t) = i.area q := by
    obtain ⟨x,y⟩ := q
    rcases ht with rfl|rfl <;> simp [i.area_periodic.first,i.area_periodic.second]
  have piece (F : Plane → Plane) (c : ContDiff ℝ 1 F) (q : Plane)
      (b : ‖F q‖ ≤ B ∧ ‖fderiv ℝ F q‖ ≤ B) :
      ‖(i.area • F) q‖ ≤ 2*A*B ∧ ‖fderiv ℝ (i.area • F) q‖ ≤ 2*A*B := by
    constructor
    · rw [Pi.smul_apply',norm_smul]
      exact (mul_le_mul (g.val q) b.1 (norm_nonneg _) pa).trans (by nlinarith)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [fderiv_smul (ci.differentiable one_ne_zero _) (c.differentiable one_ne_zero _),
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    have m := mul_le_mul (g.val q) (((fderiv ℝ F q).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right b.2 (norm_nonneg _))) (norm_nonneg _) pa
    have n := mul_le_mul (((fderiv ℝ i.area q).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (g.der q) (norm_nonneg _))) b.1 (norm_nonneg _)
      (by positivity)
    exact (add_le_add m n).trans_eq (by ring)
  refine ⟨ci.smul h.cu,ci.smul h.cv,?_,fun q => piece U h.cu q (h.u q),
    fun q => piece V h.cv q (h.v q),?_⟩
  · intro t ht q
    simp [Pi.smul_apply',pa' t ht q,(h.per t ht q).1,(h.per t ht q).2,and_self]
  intro q a b
  have p : 0 < i.area q := jac_positive i.toClockFace q
  have e := (inv_le_iff_one_le_mul₀ p).mp (g.inv q)
  apply (h.inv q a b).trans
  simp only [Pi.smul_apply',smul_comm a (i.area q),smul_comm b (i.area q),← smul_add,
    norm_smul,Real.norm_eq_abs,abs_of_pos p]
  have t := mul_le_mul_of_nonneg_right e (mul_nonneg pb (norm_nonneg (a • U q + b • V q)))
  linarith only [t,mul_nonneg pb (norm_nonneg (a • U q + b • V q))]

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
