/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularTensor
public import PlasmaLean.Design.CircularHessian

/-! # Recovering the cubic transverse field from radial Cauchy data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open PolynomialField Vacuum Design.RationalStellarator Real Harmonic

private abbrev End3 := Euclid3 →L[ℝ] Euclid3
private abbrev Hess := Euclid3 →L[ℝ] End3
variable {p : Poly}

theorem second_zero (hh : IsHarmonic p) (hz : ∀ t, fderiv ℝ (field p) (circle t) = 0)
    (t : ℝ)
    (hr : radial t (fderiv ℝ (fderiv ℝ (field p)) (circle t) (circle t) (circle t)) = 0)
    (hv : fderiv ℝ (fderiv ℝ (field p)) (circle t) (circle t) (circle t) 2 = 0) :
    fderiv ℝ (fderiv ℝ (field p)) (circle t) = 0 := by
  let J := fderiv ℝ (field p)
  let H := fderiv ℝ J (circle t)
  have hj : ContDiff ℝ 1 J := (smooth p).fderiv_right (by norm_num)
  have h0 : H (tangent t) = 0 := by
    have he := (hj.differentiable one_ne_zero (circle t)).hasFDerivAt.comp_hasDerivAt t (circle_deriv t)
    exact he.unique ((hasDerivAt_const t (0 : End3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hz))
  have sym (u v : Euclid3) : H u v = H v u :=
    ((smooth p).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v
  have vanish (v : Euclid3) := derivative_vanish t (H v)
    (derivative_constraints hh (circle t) v).1 (derivative_constraints hh (circle t) v).2
    (by rw [sym,h0]; rfl)
  have hc := vanish (circle t) hr hv
  apply ContinuousLinearMap.ext
  intro v
  apply vanish
  · rw [sym,hc]; simp [radial]
  · rw [sym,hc]; rfl

/-- Signed cubic vector for the gradient of the quartic harmonic. -/
def cubicVector (A B x y : ℝ) : ℝ × ℝ :=
  (A*(x^3-3*x*y^2)+B*(3*x^2*y-y^3), B*(x^3-3*x*y^2)-A*(3*x^2*y-y^3))

private theorem third_data (hh : IsHarmonic p) (hs : ContDiff ℝ 3 (field p))
    (x a b : Euclid3) :
    let T := fderiv ℝ (fderiv ℝ (fderiv ℝ (field p))) x
    divOp (T a b) = 0 ∧ curlOp (T a b) = 0 ∧ ∀ c : Euclid3, T a b c = T a c b := by
  let H := fderiv ℝ (fderiv ℝ (field p))
  let T := fderiv ℝ H x
  let u := fun s : ℝ => x + s • a
  have hu : HasDerivAt u a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have hj : ContDiff ℝ 2 (fderiv ℝ (field p)) := hs.fderiv_right (by norm_num)
  have ch : ContDiff ℝ 1 H := hj.fderiv_right (by norm_num)
  have d : HasDerivAt (fun s => H (u s)) (T a) 0 := by
    have hx : u 0 = x := by simp [u]
    simpa only [hx,Function.comp_def] using
      ((ch.differentiable one_ne_zero (u 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hu)
  have d1 (v : Euclid3) : HasDerivAt (fun s => H (u s) v) (T a v) 0 :=
    by simpa using d.clm_apply (hasDerivAt_const (0:ℝ) v)
  have d2 (v w : Euclid3) : HasDerivAt (fun s => H (u s) v w) (T a v w) 0 :=
    by simpa using (d1 v).clm_apply (hasDerivAt_const (0:ℝ) w)
  obtain ⟨hd,hc⟩ := differentiate_constraints (d1 b) (fun s => derivative_constraints hh (u s) b)
  refine ⟨hd,hc,fun c => (d2 b c).unique ((d2 c b).congr_of_eventuallyEq ?_)⟩
  exact Filter.Eventually.of_forall fun s =>
    ((smooth p).contDiffAt.isSymmSndFDerivAt (x := u s) (by norm_num)).eq b c

theorem transverse_cubic (hh : IsHarmonic p) (hs : ContDiff ℝ 3 (field p))
    (hz : ∀ t, fderiv ℝ (fderiv ℝ (field p)) (circle t) = 0) (t x y A B : ℝ)
    (hr : radial t (fderiv ℝ (fderiv ℝ (fderiv ℝ (field p))) (circle t)
      (circle t) (circle t) (circle t)) = 6*A)
    (hv : fderiv ℝ (fderiv ℝ (fderiv ℝ (field p))) (circle t)
      (circle t) (circle t) (circle t) 2 = 6*B) :
    let u := x • circle t + y • coordVec 2
    let v := (1/6:ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (field p))) (circle t) u u u
    angular t v = 0 ∧ (radial t v, v 2) = cubicVector A B x y := by
  let H := fderiv ℝ (fderiv ℝ (field p))
  let T := fderiv ℝ H (circle t)
  let c := circle t
  let u := x • c + y • coordVec 2
  have hj : ContDiff ℝ 2 (fderiv ℝ (field p)) := hs.fderiv_right (by norm_num)
  have ch : ContDiff ℝ 1 H := hj.fderiv_right (by norm_num)
  have ht : T (tangent t) = 0 := by
    have he := (ch.differentiable one_ne_zero (circle t)).hasFDerivAt.comp_hasDerivAt t (circle_deriv t)
    exact he.unique ((hasDerivAt_const t (0 : Hess)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hz))
  have sym (a b : Euclid3) : T a b = T b a :=
    (hj.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq a b
  have swap (a b d : Euclid3) : T a b d = T a d b :=
    (third_data hh hs (circle t) a b).2.2 d
  have recu (a b : Euclid3) :
      radial t (T a b u) = x*radial t (T a b c) + y*T a b c 2 ∧
      T a b u 2 = x*T a b c 2 - y*radial t (T a b c) ∧ angular t (T a b u) = 0 := by
    obtain ⟨hd,hc,_⟩ := third_data hh hs (circle t) a b
    obtain ⟨v,r,m,n⟩ := slots t (T a b) hd hc (by rw [swap,sym a (tangent t),ht]; rfl)
    simp only [u,c,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,radial,angular]
    unfold radial at r v
    unfold angular at m n
    refine ⟨?_,?_,?_⟩
    · linear_combination y * r
    · linear_combination y * v
    · linear_combination x * m + y * n
  obtain ⟨r₁,v₁,_⟩ := recu c c
  obtain ⟨r₂,v₂,_⟩ := recu c u
  obtain ⟨r₃,v₃,a₃⟩ := recu u u
  rw [swap c u c] at r₂ v₂
  rw [swap u u c,sym u c] at r₃ v₃
  change radial t (T c c c) = 6*A at hr
  change T c c c 2 = 6*B at hv
  rw [hr,hv] at r₁ v₁
  rw [r₁,v₁] at r₂ v₂
  rw [r₂,v₂] at r₃ v₃
  change angular t ((1/6:ℝ) • T u u u) = 0 ∧
    (radial t ((1/6:ℝ) • T u u u), ((1/6:ℝ) • T u u u) 2) = _
  simp only [angular,radial,PiLp.smul_apply,smul_eq_mul,cubicVector,Prod.mk.injEq]
  unfold radial at r₃
  unfold angular at a₃
  refine ⟨?_,?_,?_⟩
  · linear_combination a₃/6
  · linear_combination r₃/6
  · linear_combination v₃/6

end PlasmaLean.Circular.Axis
