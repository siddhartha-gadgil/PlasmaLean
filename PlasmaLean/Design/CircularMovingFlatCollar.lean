/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDualCoercivity
public import PlasmaLean.Design.CircularMovingFacePolyDerivative
public import PlasmaLean.Design.CircularMovingFacePolyCell

/-! # A two-sided smooth compact collar for a finite Fourier sum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace




namespace Frequency


open MeasureTheory CoilControl CoilControl.Newton
open scoped ContDiff

def collar (S : Finset FaceMode) (a : FaceMode → ℂ) (b : ℝ → ℝ) (t : ℝ) :=
  facePoly S (fun k => (profile b (R k 0) t : ℂ) * a k)

theorem collar_zero (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (hb : b 0 = 1) : collar S a b 0 = facePoly S a := by
  simp [collar,profile,hb]

theorem collar_radial (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (cb : Differentiable ℝ b) (t : ℝ) :
    (fun z => deriv (fun s => collar S a b s z) t) =
      facePoly S (fun k => ((deriv (profile b (R k 0)) t : ℝ) : ℂ) * a k) := by
  funext z
  have h (k : FaceMode) : Differentiable ℝ (profile b (R k 0)) :=
    cb.comp ((differentiable_const _).mul differentiable_id)
  exact (HasDerivAt.fun_sum (fun k (_ : k ∈ S) =>
    (((h k t).hasDerivAt.ofReal_comp).mul_const (a k)).mul_const (faceWave k z))).deriv

theorem collar_slice (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (cb : Differentiable ℝ b) (t : ℝ) :
    cylinderFirst (collar S a b) t ≤
    ∑ k ∈ S, ‖a k‖^2 * ((deriv (profile b (R k 0)) t)^2 +
      (R k 0)^2 * (profile b (R k 0) t)^2) := by
  rw [cylinderFirst,collar_radial S a cb,faceFirst]
  unfold collar
  rw [face_dx,face_dx,face_parseval,face_parseval,face_parseval,face_parseval,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero,zero_add,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,mul_pow,sq_abs,
    Complex.norm_real,Real.norm_eq_abs]
  have q : 1 + (k.1:ℝ)^2 + (k.2:ℝ)^2 ≤ (R k 0)^2 := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
    nlinarith [sq_abs (k.1:ℝ),sq_abs (k.2:ℝ),abs_nonneg (k.1:ℝ),abs_nonneg (k.2:ℝ),
      mul_nonneg (abs_nonneg (k.1:ℝ)) (abs_nonneg (k.2:ℝ))]
  linear_combination ‖a k‖^2 * (profile b (R k 0) t)^2 * q

theorem collar_smooth (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (cb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (Function.uncurry (collar S a b)) := by
  unfold Function.uncurry collar facePoly profile faceWave CoilControl.Newton.wave embedPoint
  simp only [phaseK_apply,← Complex.ofRealCLM_apply]
  fun_prop

theorem collar_nonneg (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (cb : Differentiable ℝ b) (t : ℝ) :
    0 ≤ cylinderFirst (collar S a b) t := by
  rw [cylinderFirst,collar_radial S a cb,faceFirst]
  unfold collar
  rw [face_dx,face_dx,face_parseval,face_parseval,face_parseval,face_parseval]
  positivity

theorem collar_bound (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) :
    Integrable (cylinderFirst (collar S a b)) ∧
    (∫ t : ℝ, cylinderFirst (collar S a b) t) ≤
      profileEnergy b 1 * ∑ k ∈ S, R k 0 * ‖a k‖^2 := by
  let f := fun k : FaceMode => fun t : ℝ => ‖a k‖^2 *
    ((deriv (profile b (R k 0)) t)^2 + (R k 0)^2 * (profile b (R k 0) t)^2)
  have db := cb.differentiable (by simp)
  have ig (k : FaceMode) : Integrable (f k) := by
    have pr := zero_lt_one.trans_le (one_le k 0)
    have c : ContDiff ℝ ∞ (profile b (R k 0)) := cb.comp (contDiff_const.mul contDiff_id)
    have p : HasCompactSupport (profile b (R k 0)) := by
      obtain ⟨r,sub⟩ := kb.isBounded.subset_ball (0:ℝ)
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((profile_support (subset_tsupport b |>.trans sub) pr).trans Metric.ball_subset_closedBall)
    exact (profile_integrable c p _).const_mul _
  have maj : Integrable (fun t => ∑ k ∈ S, f k t) :=
    integrable_finsetSum _ (fun k _ => ig k)
  constructor
  · apply maj.mono' (cylinder_continuous ((collar_smooth S a cb).of_le (by simp))).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (collar_nonneg S a db t)]
    exact collar_slice S a db t
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall (collar_nonneg S a db))
    maj (Eventually.of_forall (collar_slice S a db)))
  rw [integral_finsetSum _ (fun k _ => ig k),Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [integral_const_mul]
  change ‖a k‖^2 * profileEnergy (profile b (R k 0)) (R k 0) = _
  rw [profile_energy db (zero_lt_one.trans_le (one_le k 0))]
  ring

theorem collar_vanish (S : Finset FaceMode) (a : FaceMode → ℂ) {b : ℝ → ℝ}
    {ρ : ℝ} (supp : Function.support b ⊆ Metric.ball 0 ρ)
    {t : ℝ} (ht : ρ ≤ |t|) : collar S a b t = 0 := by
  funext q
  apply Finset.sum_eq_zero
  intro k _
  have e : profile b (R k 0) t = 0 := by
    by_contra ne
    have v := supp (show R k 0 * t ∈ Function.support b from ne)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,
      abs_of_pos (zero_lt_one.trans_le (one_le k 0))] at v
    exact v.not_ge (ht.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le k 0)))
  simp [e]

theorem flat_collar {ρ : ℝ} (pρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
    ∃ F : ℝ → Plane → ℂ, F 0 = facePoly S a ∧ ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∀ t, FacePeriodic (F t)) ∧ (∀ t, ρ ≤ |t| → F t = 0) ∧
      Integrable (cylinderFirst F) ∧ (∫ t, cylinderFirst F t) ≤ C * ∑ k ∈ S, R k 0 * ‖a k‖^2 := by
  obtain ⟨b,cb,kb,hb,supp,_⟩ := collar_profile pρ
  have p : 0 ≤ profileEnergy b 1 := integral_nonneg fun _ => by dsimp; positivity
  exact ⟨_,p,fun S a => ⟨collar S a b,collar_zero S a hb,collar_smooth S a cb,
    fun _ => polynomial_periodic _ _,fun _ => collar_vanish _ _ supp.subset,collar_bound S a cb kb⟩⟩

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
