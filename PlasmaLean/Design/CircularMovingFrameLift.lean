/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFourierLift

/-! # The inverse frame and lift bounds for a complete Fourier test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


theorem fourier_mass (i : CurvedFace) {b : Label} (cb : Continuous b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ)
      (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      let w := (L ∘ facePoly S a) * b
      weightedRow i w w ≤ C * modeMass S a := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca : Continuous i.area := jac_cont i.toClockFace
  obtain ⟨D,hD⟩ := cp.exists_bound_of_continuousOn (ca.mul (cb.pow 2)).continuousOn
  refine ⟨|D| * (2*π)^2,by positivity,?_⟩
  intro S a L hl w
  have c := facePoly_cont S a
  have cw : Continuous w := (L.continuous.comp c).mul cb
  have sum : (∑ k ∈ S, ‖a k‖^2) ≤ modeMass S a :=
    Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _) (Frequency.one_le k 0)
  have h : (∫ q, ‖facePoly S a q‖^2 ∂cellMeasure) =
      (2*π)^2 * ∑ k ∈ S, ‖a k‖^2 := by
    erw [← cell_eq (c.norm.pow 2),← cell_face_parseval S a]
    congr 1
    funext q
    rw [Pi.pow_apply,Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.le.trans (mul_le_mul_of_nonneg_left sum (sq_nonneg _))) (abs_nonneg D))
  rw [weightedRow,← integral_const_mul]
  apply integral_mono_ae (cell_integrable ((ca.mul cw).mul cw))
    (cell_integrable (continuous_const.mul (c.norm.pow 2)))
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have le : i.area q * b q^2 ≤ |D| :=
    (le_abs_self _).trans ((hD q hq).trans (le_abs_self _))
  have v := L.le_of_opNorm_le hl (facePoly S a q)
  rw [one_mul,Real.norm_eq_abs] at v
  have t := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at t
  apply le_trans _ (mul_le_mul le t (sq_nonneg _) (abs_nonneg _))
  simp only [Pi.mul_apply,w,Function.comp_apply]
  exact le_of_eq (by ring)

theorem CurvedFace.frame_lift (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) (d : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ)
      (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      AngularLift i j d (L ∘ facePoly S a) (C * modeMass S a) := by
  obtain ⟨r,s,cr,pr,cs,ps,fr⟩ := i.frame_inverse d
  have ck : IsClosed (range j.toTestFace.map) := j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨A,pA,x⟩ := i.fourier_lift ck off (cr.of_le (by simp)) pr
  obtain ⟨B,pB,y⟩ := i.fourier_lift ck off (cs.of_le (by simp)) ps
  have cr₁ : ContDiff ℝ 1 r := cr.of_le (by simp)
  have cs₁ : ContDiff ℝ 1 s := cs.of_le (by simp)
  obtain ⟨D,pD,m⟩ := fourier_mass i (frameRemainder_cont i cr₁ cs₁)
  refine ⟨A+B+D,by positivity,?_⟩
  intro S a L hL
  obtain ⟨u,cu,ku,zu,eu,bu⟩ := x S a L hL
  obtain ⟨v,cv,kv,zv,ev,bv⟩ := y S a L hL
  refine ⟨L.continuous.comp (facePoly_cont S a),r,s,u,v,cr₁,cs₁,fr,cu.of_le (by norm_num),
    ku,cv.of_le (by norm_num),kv,funext fun q => (eu q).trans (mul_comm _ _),
    funext fun q => (ev q).trans (mul_comm _ _),fun q => zu _ (mem_range_self q),
    fun q => zv _ (mem_range_self q),?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add bu bv) (m S a L hL)

end Persist
end PlasmaLean.Circular.Construction.Flow
