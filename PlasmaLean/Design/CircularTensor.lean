/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularVelocity
public import PlasmaLean.Theory.Circular.Response
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The transverse quadratic field of a cubic harmonic perturbation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open PolynomialField Vacuum Design.RationalStellarator Real Harmonic


/-- Differentiate the divergence and curl constraints along a curve of Jacobians. -/
theorem differentiate_constraints {J : ℝ → Euclid3 →L[ℝ] Euclid3} {L : Euclid3 →L[ℝ] Euclid3}
    (h : HasDerivAt J L 0) (vac : ∀ s, divOp (J s) = 0 ∧ curlOp (J s) = 0) :
    divOp L = 0 ∧ curlOp L = 0 := by
  have entry (i j : Fin 3) :
      HasDerivAt (fun s => J s (coordVec j) i) (L (coordVec j) i) 0 := by
    exact (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((ContinuousLinearMap.apply ℝ Euclid3 (coordVec j) :
        (Euclid3 →L[ℝ] Euclid3) →L[ℝ] Euclid3).hasFDerivAt.comp_hasDerivAt 0 h)
  constructor
  · rw [divOp_apply]
    apply (((entry 0 0).add (entry 1 1)).add (entry 2 2)).unique
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s =>
      (divOp_apply (J s)).symm.trans ((vac s).1))
  · apply (curlOp_eq_zero_iff _).mpr
    intro i j
    exact (entry i j).unique ((entry j i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s =>
        (curlOp_eq_zero_iff (J s)).mp ((vac s).2) i j)))

theorem derivative_constraints {p : Poly} (hh : IsHarmonic p) (x v : Euclid3) :
    let L := fderiv ℝ (fderiv ℝ (field p)) x v
    divOp L = 0 ∧ curlOp L = 0 := by
  let J := fderiv ℝ (field p)
  let L := fderiv ℝ J x v
  let u := fun s : ℝ => x + s • v
  have hu : HasDerivAt u v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hJ : ContDiff ℝ 1 J := (smooth p).fderiv_right (by norm_num)
  have h : HasDerivAt (fun s => J (u s)) L 0 := by
    have hx : u 0 = x := by simp [u]
    simpa only [hx,Function.comp_def] using
      ((hJ.differentiable one_ne_zero (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu)
  have vac := PolynomialField.vacuum p hh
  exact differentiate_constraints h (fun s =>
    ⟨vac.div_eq_zero (u s) trivial,vac.curl_eq_zero (u s) trivial⟩)

theorem slots (t : ℝ) (L : Euclid3 →L[ℝ] Euclid3)
    (hd : divOp L = 0) (hc : curlOp L = 0) (ht : L (tangent t) = 0) :
    L (coordVec 2) 2 = -radial t (L (circle t)) ∧
    radial t (L (coordVec 2)) = L (circle t) 2 ∧
    angular t (L (circle t)) = 0 ∧ angular t (L (coordVec 2)) = 0 := by
  have e := (curlOp_eq_zero_iff L).mp hc
  have tr : radial t (L (circle t)) + angular t (L (tangent t)) +
      L (coordVec 2) 2 = divOp L := by
    simp only [radial, angular, tangent, circle, map_add, map_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, divOp_apply]
    linear_combination (L (coordVec 0) 0 + L (coordVec 1) 1) * sin_sq_add_cos_sq t
  rw [ht,hd,show angular t 0 = 0 by simp [angular]] at tr
  have h (i : Fin 3) : -sin t * L (coordVec i) 0 + cos t * L (coordVec i) 1 = 0 := by
    rw [e 0 i,e 1 i]
    simpa [tangent] using congrArg (fun z : Euclid3 => z i) ht
  refine ⟨by linarith,?_,?_,h 2⟩
  · simp only [radial,circle,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [e 0 2,e 1 2]
  · simp only [angular,circle,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination cos t * h 0 + sin t * h 1

/-- Harmonicity and symmetry recover the full transverse quadratic term
from the two Cauchy coefficients on the radial ray. -/
theorem transverse_quadratic {p : Poly} (hh : IsHarmonic p)
    (hz : ∀ t, fderiv ℝ (field p) (circle t) = 0) (t x y A B : ℝ)
    (hr : radial t (fderiv ℝ (fderiv ℝ (field p)) (circle t) (circle t) (circle t)) = 2*A)
    (hv : fderiv ℝ (fderiv ℝ (field p)) (circle t) (circle t) (circle t) 2 = 2*B) :
    let u := x • circle t + y • coordVec 2
    let v := (1/2:ℝ) • fderiv ℝ (fderiv ℝ (field p)) (circle t) u u
    angular t v = 0 ∧ (radial t v, v 2) = Control.force A B x y := by
  let J := fderiv ℝ (field p)
  let H := fderiv ℝ J (circle t)
  have hj : ContDiff ℝ 1 J := (smooth p).fderiv_right (by norm_num)
  have h0 : H (tangent t) = 0 := by
    have he := (hj.differentiable one_ne_zero (circle t)).hasFDerivAt.comp_hasDerivAt t (circle_deriv t)
    exact he.unique ((hasDerivAt_const t (0 : Euclid3 →L[ℝ] Euclid3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hz))
  have sym (u v : Euclid3) : H u v = H v u :=
    ((smooth p).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v
  have data (v : Euclid3) := slots t (H v) (derivative_constraints hh (circle t) v).1
    (derivative_constraints hh (circle t) v).2 (by rw [sym,h0]; rfl)
  obtain ⟨cc,cz,ac,az⟩ := data (circle t)
  obtain ⟨zz,zc,_,av⟩ := data (coordVec 2)
  rw [sym (coordVec 2) (circle t)] at zz zc
  change radial t (H (circle t) (circle t)) = 2*A at hr
  change H (circle t) (circle t) 2 = 2*B at hv
  rw [hr] at cc
  rw [hv] at cz
  rw [cz] at zz
  rw [cc] at zc
  change let u := x • circle t + y • coordVec 2
         let v := (1/2:ℝ) • H u u
         angular t v = 0 ∧ (radial t v, v 2) = Control.force A B x y
  simp only [map_add,map_smul,add_apply,smul_apply,
    sym (coordVec 2) (circle t),angular,radial,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    Control.force,Prod.mk.injEq]
  unfold angular at ac az av
  unfold radial at hr cz zc
  refine ⟨?_,?_,?_⟩
  · linear_combination x^2/2 * ac + x*y * az + y^2/2 * av
  · linear_combination x^2/2 * hr + x*y * cz + y^2/2 * zc
  · linear_combination x^2/2 * hv + x*y * cc + y^2/2 * zz

end PlasmaLean.Circular.Axis
