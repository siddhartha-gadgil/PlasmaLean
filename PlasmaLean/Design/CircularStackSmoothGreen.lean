/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmoothPressure

/-! # Green energy on smooth obstructions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real MeasureTheory Set

namespace SmoothBoundary

private def box := Ioc 0 (2*π) ×ˢ Ioc 0 (2*π)
private def μ := ((volume : Measure ℝ).prod volume).restrict box

private theorem integrable {f : ℝ × ℝ → ℝ} (cf : Continuous f) : Integrable f μ :=
  (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    cf.continuousOn).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem box_eq {f : ℝ × ℝ → ℝ} (cf : Continuous f) :
    (∫ z, f z ∂μ) = ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f (x,y) := by
  have h := integrable cf
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  unfold μ box at *
  rw [← Measure.prod_restrict] at h ⊢
  exact integral_prod f h


def cell (v : AnglePoint → ℝ) := ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, v (x,y)

def along (ω : ℝ) (w : AnglePoint → ℝ) (z : AnglePoint) := fderiv ℝ w z (ω,1)

structure Periodic (v : AnglePoint → ℝ) : Prop where
  first : ∀ x y, v (x+2*π,y) = v (x,y)
  second : ∀ x y, v (x,y+2*π) = v (x,y)

private theorem shift {w : ℝ × ℝ → ℝ} (dw : Differentiable ℝ w)
    (a : ℝ × ℝ) (e : ∀ z, w (z+a) = w z) (z : ℝ × ℝ) :
    fderiv ℝ w (z+a) = fderiv ℝ w z := by
  have d := (dw (z+a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const a)
  rw [show w ∘ (fun x => id x + a) = w from funext e] at d
  exact d.fderiv.symm


theorem Periodic.along_per {w : AnglePoint → ℝ} (h : Periodic w)
    (cw : ContDiff ℝ 2 w) (ω : ℝ) : Periodic (along ω w) := by
  have dw := cw.differentiable (by norm_num)
  constructor
  · intro x y
    have e := shift dw (2*π,0) (by rintro ⟨s,t⟩; simpa using h.first s t) (x,y)
    simpa [along] using DFunLike.congr_fun e (ω,1)
  · intro x y
    have e := shift dw (0,2*π) (by rintro ⟨s,t⟩; simpa using h.second s t) (x,y)
    simpa [along] using DFunLike.congr_fun e (ω,1)

theorem mean_zero {v : AnglePoint → ℝ} (cv : ContDiff ℝ 1 v)
    (pv : Periodic v) (ω : ℝ) : cell (along ω v) = 0 := by
  have c : Continuous (along ω v) :=
    (cv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 : Continuous (fun _ : AnglePoint => (1:ℝ)) := continuous_const
  have area : (∫ _ : AnglePoint, (1:ℝ) ∂μ) = (2*π)^2 := by
    rw [box_eq c1]
    simp [pow_two]
    ring
  have total : (∫ z, 1 + along ω v z ∂μ) = (2*π)^2 :=
    (box_eq (c1.add c)).trans (meridian_mean ω cv pv.first pv.second)
  rw [integral_add (integrable c1) (integrable c),area] at total
  rw [cell,← box_eq c]
  exact add_left_cancel (total.trans (add_zero _).symm)

theorem parts {w v : AnglePoint → ℝ} (cw : ContDiff ℝ 1 w) (pw : Periodic w)
    (cv : ContDiff ℝ 1 v) (pv : Periodic v) (ω : ℝ) :
    cell (w * along ω v) = -cell (along ω w * v) := by
  have h := mean_zero (v := w*v) (cw.mul cv)
    ⟨by intros; simp [pw.first,pv.first],by intros; simp [pw.second,pv.second]⟩ ω
  have e : along ω (w*v) = w * along ω v + along ω w * v := by
    funext z
    unfold along
    rw [fderiv_mul (cw.differentiable one_ne_zero z) (cv.differentiable one_ne_zero z)]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
    ring
  have ca : Continuous (w * along ω v) := cw.continuous.mul
    ((cv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have cb : Continuous (along ω w * v) :=
    ((cw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul cv.continuous
  rw [e,cell,← box_eq (ca.add cb)] at h
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable ca) (integrable cb),
    box_eq ca,box_eq cb] at h
  exact eq_neg_of_add_eq_zero_left h

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
