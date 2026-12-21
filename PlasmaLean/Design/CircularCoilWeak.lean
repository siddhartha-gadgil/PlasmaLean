/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilPeriod

/-! # From weak pressure tests to invariance in straight angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real MeasureTheory Set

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

private theorem vanish {v : ℝ × ℝ → ℝ} (cv : Continuous v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y))
    (h : (∫ z, v z * v z ∂μ) = 0) : ∀ z, v z = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg (f := fun z => v z * v z)
    (fun z => mul_self_nonneg _) (integrable (cv.mul cv))).mp h
  unfold μ at ae
  have eq := Measure.eqOn_of_ae_eq ae (cv.mul cv).continuousOn continuousOn_const (by
    rw [box,interior_prod_eq,interior_Ioc,closure_prod_eq,closure_Ioo two_pi_pos.ne]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rintro ⟨x,y⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x 0
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos y 0
  simp only [zero_add] at hn hm
  have z := eq (show (x-n • (2*π), y-m • (2*π)) ∈ box from ⟨hn,hm⟩)
  have a : Function.Periodic (fun t => v (t,y)) (2*π) := fun t => pa t y
  have b : Function.Periodic (fun t => v (x-n • (2*π),t)) (2*π) := fun t => pu _ t
  rw [← a.sub_zsmul_eq (x := x) n,← b.sub_zsmul_eq (x := y) m]
  exact mul_self_eq_zero.mp z

private theorem shift {w : ℝ × ℝ → ℝ} (dw : Differentiable ℝ w)
    (a : ℝ × ℝ) (e : ∀ z, w (z+a) = w z) (z : ℝ × ℝ) :
    fderiv ℝ w (z+a) = fderiv ℝ w z := by
  have d := (dw (z+a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const a)
  rw [show w ∘ (fun x => id x + a) = w from funext e] at d
  exact d.fderiv.symm

theorem single_test {ω : ℝ} {w : ℝ × ℝ → ℝ} (cw : ContDiff ℝ 2 w)
    (pa : ∀ x y, w (x+2*π,y) = w (x,y)) (pu : ∀ x y, w (x,y+2*π) = w (x,y))
    (weak : let v := fun z => fderiv ℝ w z (ω,1)
            (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ v (x,y) (ω,1)) = 0) :
    ∀ z, fderiv ℝ w z (ω,1) = 0 := by
  let v := fun z => fderiv ℝ w z (ω,1)
  have cv : ContDiff ℝ 1 v :=
    (cw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have dw := cw.differentiable (by norm_num)
  have a (x y : ℝ) : v (x+2*π,y) = v (x,y) := by
    have h := shift dw (2*π,0) (by rintro ⟨s,t⟩; simpa using pa s t) (x,y)
    simpa [v] using DFunLike.congr_fun h (ω,1)
  have b (x y : ℝ) : v (x,y+2*π) = v (x,y) := by
    have h := shift dw (0,2*π) (by rintro ⟨s,t⟩; simpa using pu s t) (x,y)
    simpa [v] using DFunLike.congr_fun h (ω,1)
  apply vanish cv.continuous a b
  have cm : ContDiff ℝ 1 (w*v) := (cw.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul cv
  have mean := meridian_mean ω cm (by intros; simp [pa,a]) (by intros; simp [pu,b])
  let p := fun z => w z * fderiv ℝ v z (ω,1)
  have cp : Continuous p := cw.continuous.mul
    ((cv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h0 : (∫ z, p z ∂μ) = 0 := (box_eq cp).trans weak
  have c1 : Continuous (fun _ : ℝ × ℝ => (1:ℝ)) := continuous_const
  have area : (∫ _ : ℝ × ℝ, (1:ℝ) ∂μ) = (2*π)^2 := by
    rw [box_eq c1]
    simp [pow_two]
    ring
  have e (z : ℝ × ℝ) : 1 + p z + v z * v z = 1 + fderiv ℝ (w*v) z (ω,1) := by
    rw [fderiv_mul (dw z) (cv.differentiable one_ne_zero z)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    exact add_assoc _ _ _
  have cp1 : Continuous (fun z => 1 + p z) := c1.add cp
  have cs : Continuous (fun z => v z * v z) := cv.continuous.mul cv.continuous
  have total : (∫ z, 1 + p z + v z * v z ∂μ) = (2*π)^2 := by
    rw [box_eq (show Continuous (fun z => 1 + p z + v z * v z) from cp1.add cs)]
    simp_rw [e]
    exact mean
  rw [integral_add (integrable cp1) (integrable cs),
    integral_add (integrable c1) (integrable cp),area,h0] at total
  linarith

theorem weak_invariant {ω : ℝ} {w : ℝ × ℝ → ℝ} (cw : ContDiff ℝ 2 w)
    (pa : ∀ x y, w (x+2*π,y) = w (x,y)) (pu : ∀ x y, w (x,y+2*π) = w (x,y))
    (weak : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v →
      (∀ x y, v (x+2*π,y) = v (x,y)) → (∀ x y, v (x,y+2*π) = v (x,y)) →
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ v (x,y) (ω,1)) = 0) :
    ∀ z, fderiv ℝ w z (ω,1) = 0 := by
  apply single_test cw pa pu
  apply weak
  · exact (cw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  · intro x y
    have h := shift (cw.differentiable (by norm_num)) (2*π,0)
      (by rintro ⟨s,t⟩; simpa using pa s t) (x,y)
    simpa using DFunLike.congr_fun h (ω,1)
  · intro x y
    have h := shift (cw.differentiable (by norm_num)) (0,2*π)
      (by rintro ⟨s,t⟩; simpa using pu s t) (x,y)
    simpa using DFunLike.congr_fun h (ω,1)

end PlasmaLean.Circular.CoilControl
