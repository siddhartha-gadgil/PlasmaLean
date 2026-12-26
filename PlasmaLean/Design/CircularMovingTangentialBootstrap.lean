/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialCoordinate
public import PlasmaLean.Design.CircularMovingSpectralInversion

/-! # Angular regularity of the weak tangential trace -/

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


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

namespace Frequency

variable {i j : CurvedFace} {U : Set Space} {B : Space → Space}

namespace TangentialTrace
variable {e d : Plane} {P Q : AmbientShift} {n : ℕ} {v : gradientSpace U}
    (T : TangentialTrace U (coordinate i e))

private theorem comp_iterate (L : gradientSpace U →L[ℝ] ℝ) {F : ℝ → gradientSpace U}
    (c : ContDiffAt ℝ n F 0) : iteratedDeriv n (fun t => L (F t)) 0 = L (iteratedDeriv n F 0) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have cd : ContDiffAt ℝ n (deriv F) 0 := c.derivWithin (by simp)
    have eq : deriv (fun t => L (F t)) =ᶠ[𝓝 0] fun t => L (deriv F t) := by
      filter_upwards [c.eventually (by simp)] with t ht
      exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',eq.iteratedDeriv_eq n,ih cd]

private theorem mode_energy (a b w : ℝ) (n : ℕ) :
    (iteratedDeriv n (fun r : ℝ => cos (w*r)*a + sin (w*r)*b) 0)^2 +
    (iteratedDeriv n (fun r : ℝ => cos (w*r)*b - sin (w*r)*a) 0)^2 =
      (w^n)^2 * (a^2+b^2) := by
  let F := fun r : ℝ => cos (w*r)*a + sin (w*r)*b
  let G := fun r : ℝ => cos (w*r)*b - sin (w*r)*a
  have df : deriv F = fun t => w * G t := by
    funext t
    have d := (hasDerivAt_id' t).const_mul w
    unfold F G
    erw [((d.cos.mul_const a).add (d.sin.mul_const b)).deriv]
    ring
  have dg : deriv G = fun t => -w * F t := by
    funext t
    have d := (hasDerivAt_id' t).const_mul w
    unfold F G
    erw [((d.cos.mul_const b).sub (d.sin.mul_const a)).deriv]
    ring
  change (iteratedDeriv n F 0)^2 + (iteratedDeriv n G 0)^2 = _
  induction n with
  | zero => simp [F,G]
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',df,dg,iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field,pow_succ]
    linear_combination w^2 * ih

/-- The two opposite signed modes preserve the exact squared weight of an
angular derivative, including odd orders. -/
theorem derivative_energy (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (sh : P.Translates i d) (c : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0)
    (k : FaceMode) :
    let w := iteratedDeriv n (fun t => P.pullGradient U t v) 0
    (T.coeff k w)^2 + (T.coeff (-k) w)^2 =
      (angularRate k d ^ n)^2 * ((T.coeff k v)^2 + (T.coeff (-k) v)^2) := by
  dsimp only
  rw [← comp_iterate _ c,← comp_iterate _ c]
  have neg : angularRate (-k) d = -angularRate k d := by simp [angularRate]; ring
  simp_rw [T.translate mu inv sh,neg,neg_neg,neg_mul,cos_neg,sin_neg]
  simpa only [sub_eq_add_neg,neg_mul] using mode_energy (T.coeff k v) (T.coeff (-k) v)
    (angularRate k d) n

theorem axis_summable (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (sh : P.Translates i d) (c : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0) :
    Summable (fun k => (angularRate k d ^ n * T.coeff k v)^2 / R k 0) := by
  let w := iteratedDeriv n (fun t => P.pullGradient U t v) 0
  have a := T.summable w
  have b := a.comp_injective (Equiv.neg FaceMode).injective
  apply (a.add b).of_nonneg_of_le
  · exact fun k => div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le k 0))
  intro k
  have r : R (-k) 0 = R k 0 := by simp [R]
  change _ ≤ (T.coeff k w)^2 / R k 0 + (T.coeff (-k) w)^2 / R (-k) 0
  rw [r,← add_div,T.derivative_energy mu inv sh c k,mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
    (zero_le_one.trans (one_le k 0))

/-- Full H^(n−1/2) summability follows from the two pure angular orbits. -/
theorem order_summable (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U) (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (cp : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0)
    (cq : ContDiffAt ℝ n (fun t => Q.pullGradient U t v) 0) :
    Summable (fun k => (R k 0 ^ n * T.coeff k v)^2 / R k 0) := by
  have a := T.axis_summable mu inv hp cp
  have b := T.axis_summable mu inq hq cq
  simp only [angularRate,mul_one,mul_zero,add_zero,zero_add] at a b
  apply (((T.summable v).add a |>.add b).mul_left ((3^n:ℝ)^2)).of_nonneg_of_le
  · exact fun k => div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le k 0))
  intro k
  have p := zero_lt_one.trans_le (one_le k 0)
  let x := |(k.1 : ℝ)|
  let y := |(k.2 : ℝ)|
  let m := max (max 1 x) y
  have mx : x ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have my : y ≤ m := le_max_right _ _
  have mo : 1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have dist : R k 0 ≤ 3*m := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
    change 1+x+y ≤ _
    linarith
  have mm : (m^n)^2 ≤ 1 + ((k.1 : ℝ)^n)^2 + ((k.2 : ℝ)^n)^2 := by
    rcases max_choice (max 1 x) y with h | h
    · rcases max_choice 1 x with h' | h'
      · simp only [m,h,h',one_pow]
        exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
      · rw [show m = x from h.trans h']
        unfold x
        rw [← abs_pow,sq_abs]
        linarith [sq_nonneg ((k.2:ℝ)^n)]
    · rw [show m = y from h]
      unfold y
      rw [← abs_pow,sq_abs]
      linarith [sq_nonneg ((k.1:ℝ)^n)]
  have est := pow_le_pow_left₀ (by positivity : 0 ≤ R k 0 ^ n)
    (pow_le_pow_left₀ p.le dist n) 2
  rw [mul_pow,mul_pow] at est
  have h := mul_le_mul_of_nonneg_right (est.trans (mul_le_mul_of_nonneg_left mm
    (sq_nonneg _))) (sq_nonneg (T.coeff k v))
  simp only [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ p.le
  linarith only [h]

/-- The trace is represented by an actual continuous periodic function as
soon as the angular derivatives reach the synthesis threshold. -/
theorem realize {s : ℕ} (hs : 4 ≤ s) (hn : s+1 ≤ n)
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U) (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (cp : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0)
    (cq : ContDiffAt ℝ n (fun t => Q.pullGradient U t v) 0) :
    ∃ x : ScalarModes, ∀ k, realLoad (synthesis s x) k = T.coeff k v := by
  let y := fun k => R k 0 ^ s * T.coeff k v
  have sm : Summable (fun k => (y k)^2) := by
    apply (T.order_summable mu inv inq hp hq cp cq).of_nonneg_of_le (fun k => sq_nonneg _)
    intro k
    have p := one_le k 0
    have z := zero_lt_one.trans_le p
    rw [le_div_iff₀ z]
    unfold y
    rw [mul_pow,mul_pow,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ (R k 0 ^ (s+1))^2 := by
        rw [pow_succ (R k 0) s,mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ p (by norm_num)) (sq_nonneg _)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ p hn) 2
  have m : Memℓp y 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using sm
  let x : ScalarModes := ((2*π)^2)⁻¹ • (⟨y,m⟩ : ScalarModes)
  refine ⟨x,fun k => ?_⟩
  rw [realLoad_synthesis hs]
  change (2*π)^2 * (((2*π)^2)⁻¹ * (R k 0 ^ s * T.coeff k v) / R k 0 ^ s) = _
  have pos := zero_lt_one.trans_le (one_le k 0)
  field_simp

end TangentialTrace
end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
