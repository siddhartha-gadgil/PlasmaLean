/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyOperator


/-! # Time and space derivatives of the Cauchy series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {p : U × ℂ}
  (ha : AnalyticAt ℂ A p.1) (hf : AnalyticAt ℂ f p.1)

include ha hf

theorem term_analytic (n : ℕ) : AnalyticAt ℂ (term A f n) p :=
  ((analyticAt_snd.pow n).div_const (c := (n.factorial:ℂ))).smul
    ((iterate_analytic ha hf n).comp analyticAt_fst)

private theorem term_apply (n : ℕ) (v : U × ℂ) :
    fderiv ℂ (term A f n) p v =
      (p.2^n / (n.factorial:ℂ)) • fderiv ℂ (iterate A f n) p.1 v.1 +
      ((n.factorial:ℂ)⁻¹ * ((n:ℂ)*p.2^(n-1)*v.2)) • iterate A f n p.1 := by
  have d := (iterate_analytic ha hf n).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst
  have c := ((hasFDerivAt_snd (𝕜 := ℂ) (p := p)).pow n).mul_const (n.factorial:ℂ)⁻¹
  have e := (c.smul d).fderiv
  unfold term
  simp only [div_eq_mul_inv]
  refine (DFunLike.congr_fun e v).trans ?_
  simp [nsmul_eq_mul]

theorem term_step (n : ℕ) :
    fderiv ℂ (term A f (n+1)) p (0,1) =
      A p.1 ((fderiv ℂ (term A f n) p).comp (ContinuousLinearMap.inl ℂ U ℂ)) := by
  have tang : (fderiv ℂ (term A f n) p).comp (ContinuousLinearMap.inl ℂ U ℂ) =
      (p.2^n / (n.factorial:ℂ)) • fderiv ℂ (iterate A f n) p.1 := by
    ext v
    simp [term_apply ha hf]
  rw [tang,map_smul,term_apply ha hf]
  simp only [map_zero,smul_zero,zero_add,Nat.add_sub_cancel,mul_one,iterate]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  have h : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp

theorem term_zero : fderiv ℂ (term A f 0) p (0,1) = 0 := by
  simp [term_apply ha hf]

end PlasmaLean.Circular.Construction.Flow.Cauchy
