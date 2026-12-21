/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilPeriod
public import PlasmaLean.Design.CircularGapDefs

/-! # One-sided directional derivatives on a doubly periodic torus -/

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
    (pos : ∀ z, 0 ≤ v z) (h : (∫ z, v z ∂μ) = 0) : ∀ z, v z = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg pos (integrable cv)).mp h
  unfold μ at ae
  have eq := Measure.eqOn_of_ae_eq ae cv.continuousOn continuousOn_const (by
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
  exact z

private theorem shift {w : ℝ × ℝ → ℝ} (dw : Differentiable ℝ w)
    (a : ℝ × ℝ) (e : ∀ z, w (z+a) = w z) (z : ℝ × ℝ) :
    fderiv ℝ w (z+a) = fderiv ℝ w z := by
  have d := (dw (z+a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const a)
  rw [show w ∘ (fun x => id x + a) = w from funext e] at d
  exact d.fderiv.symm

theorem sign_rigidity {v : ℝ × ℝ → ℝ} (cv : ContDiff ℝ 1 v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y))
    (d : ℝ × ℝ) (nonpos : ∀ p, fderiv ℝ v p d ≤ 0) : ∀ p, fderiv ℝ v p d = 0 := by
  let D := fun e p => fderiv ℝ v p e
  have cd (e) : Continuous (D e) := (cv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mean (w : ℝ) : (∫ z, D (w,1) z ∂μ) = 0 := by
    have c : Continuous (fun _ : ℝ × ℝ => (1:ℝ)) := continuous_const
    have area : (∫ _ : ℝ × ℝ, (1:ℝ) ∂μ) = (2*π)^2 := by
      rw [box_eq c]
      simp [pow_two]
      ring
    have sum := (box_eq (c.add (cd (w,1)))).trans (meridian_mean w cv pa pu)
    simp only [Pi.add_apply] at sum
    rw [integral_add (integrable c) (integrable (cd (w,1))), area] at sum
    exact add_left_cancel (sum.trans (add_zero _).symm)
  have dec (p) : D d p = D (d.1,1) p + (d.2-1) * D (0,1) p := by
    have e : d = (d.1,1) + (d.2-1) • ((0,1) : ℝ × ℝ) := by ext <;> simp
    exact (congrArg (fderiv ℝ v p) e).trans (by rw [map_add,map_smul]; rfl)
  have z : (∫ p, -D d p ∂μ) = 0 := by
    rw [integral_neg]
    simp_rw [dec]
    rw [integral_add (integrable (cd _)) ((integrable (cd _)).const_mul _),
      integral_const_mul,mean,mean]
    simp
  have dv := cv.differentiable one_ne_zero
  have a (x y : ℝ) : -D d (x+2*π,y) = -D d (x,y) := by
    have h := shift dv (2*π,0) (by rintro ⟨s,t⟩; simpa using pa s t) (x,y)
    simpa [D] using congrArg Neg.neg (DFunLike.congr_fun h d)
  have b (x y : ℝ) : -D d (x,y+2*π) = -D d (x,y) := by
    have h := shift dv (0,2*π) (by rintro ⟨s,t⟩; simpa using pu s t) (x,y)
    simpa [D] using congrArg Neg.neg (DFunLike.congr_fun h d)
  exact fun p => neg_eq_zero.mp (vanish (cd d).neg a b (fun q => neg_nonneg.mpr (nonpos q)) z p)

end PlasmaLean.Circular.CoilControl
