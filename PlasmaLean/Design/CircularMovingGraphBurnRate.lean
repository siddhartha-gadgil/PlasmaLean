/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lower bound on the event rate with velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open MeasureTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem plus {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

omit [IsProbabilityMeasure μ] in
private theorem minus {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private theorem orthogonal {k A B : X → ℝ} {m : ℝ}
    (ik : Integrable k μ) (ia : Integrable A μ) (ib : Integrable B μ)
    (ikk : Integrable (fun x => k x ^ 2) μ)
    (ika : Integrable (fun x => k x * A x) μ)
    (ikb : Integrable (fun x => k x * B x) μ)
    (iaa : Integrable (fun x => A x * A x) μ)
    (ibb : Integrable (fun x => B x * B x) μ)
    (iab : Integrable (fun x => A x * B x) μ)
    (mk : ∫ x, k x ∂μ = m) (ma : ∫ x, A x ∂μ = m) (mb : ∫ x, B x ∂μ = m)
    (aa : ∫ x, A x * A x ∂μ = ∫ x, k x * A x ∂μ)
    (bb : ∫ x, B x * B x ∂μ = ∫ x, k x * B x ∂μ)
    (ab : ∫ x, A x * B x ∂μ = m*m) :
    (∫ x, k x * A x + k x * B x ∂μ) ≤ (∫ x, k x ^ 2 ∂μ) + m ^ 2 := by
  have h := integral_mono (((plus ika ikb).const_mul 2).add
      ((minus (plus ia ib) ik).const_mul (2*m)))
    (plus (plus (plus (plus ikk iaa) ibb) (iab.const_mul 2))  (integrable_const (μ := μ) (m^2)))
    (by
      intro x
      change 2 * (k x * A x + k x * B x) + 2*m*(A x + B x - k x) ≤
        k x ^ 2 + A x*A x + B x*B x + 2*(A x*B x) + m^2
      nlinarith only [sq_nonneg (k x - A x - B x + m)])
  simp only [Pi.add_apply] at h
  rw [integral_add ((plus ika ikb).const_mul 2) ((minus (plus ia ib) ik).const_mul (2*m)),
    integral_add (plus (plus (plus ikk iaa) ibb) (iab.const_mul 2)) (integrable_const _),
    integral_add (plus (plus ikk iaa) ibb) (iab.const_mul 2),
    integral_add (plus ikk iaa) ibb, integral_add ikk iaa, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub (plus ia ib) ik,
    integral_add ia ib, integral_add ika ikb, aa, bb, ab, ma, mb, mk] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [integral_add ika ikb]
  linarith

/-- The sum of the two marginal rates, weighted by the event kernel. -/
def selected (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ) (z : X × Y) : ℝ :=
  k z * (∫ y, k (z.1,y) ∂ν) + k z * (∫ x, k (x,z.2) ∂μ)

/-- Orthogonality of the two centered conditional means on the launch product.
The weighted integral is the sum of their uncentered second moments. -/
theorem selected_bound {k : X × Y → ℝ} (mk : Measurable k)
    {C : ℝ} (bd : ∀ z, ‖k z‖ ≤ C) :
    Integrable (selected μ ν k) (μ.prod ν) ∧
    (∫ z, selected μ ν k z ∂μ.prod ν) ≤
      (∫ z, k z ^ 2 ∂μ.prod ν) + (∫ z, k z ∂μ.prod ν)^2 := by
  let A := fun x => ∫ y, k (x,y) ∂ν
  let B := fun y => ∫ x, k (x,y) ∂μ
  have ba (x) : ‖A x‖ ≤ C := by
    simpa [A] using norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun y => k (x,y)) (Filter.Eventually.of_forall fun y => bd (x,y))
  have bb (y) : ‖B y‖ ≤ C := by
    simpa [B] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => k (x,y)) (Filter.Eventually.of_forall fun x => bd (x,y))
  have ik : Integrable k (μ.prod ν) :=
    .of_bound mk.aestronglyMeasurable C (Filter.Eventually.of_forall bd)
  have ia : Integrable (fun z : X × Y => A z.1) (μ.prod ν) := ik.integral_prod_left.comp_fst ν
  have ib : Integrable (fun z : X × Y => B z.2) (μ.prod ν) := ik.integral_prod_right.comp_snd μ
  have ba' : ∀ᵐ z ∂μ.prod ν, ‖A z.1‖ ≤ C := Filter.Eventually.of_forall fun z => ba z.1
  have bb' : ∀ᵐ z ∂μ.prod ν, ‖B z.2‖ ≤ C := Filter.Eventually.of_forall fun z => bb z.2
  have ika := ik.mul_bdd ia.aestronglyMeasurable ba'
  have ikb := ik.mul_bdd ib.aestronglyMeasurable bb'
  have iaa := ia.mul_bdd ia.aestronglyMeasurable ba'
  have ibb := ib.mul_bdd ib.aestronglyMeasurable bb'
  refine ⟨plus ika ikb, orthogonal ik ia ib ?_ ika ikb iaa ibb
    (ia.mul_bdd ib.aestronglyMeasurable bb') rfl ?_ ?_ ?_ ?_ ?_⟩
  · simpa only [sq] using ik.mul_bdd ik.aestronglyMeasurable (Filter.Eventually.of_forall bd)
  · rw [integral_prod _ ia, integral_prod _ ik]
    simp [A]
  · rw [integral_prod_symm _ ib, integral_prod_symm _ ik]
    simp [B]
  · rw [integral_prod _ iaa, integral_prod _ ika]
    simp [A, integral_mul_const]
  · rw [integral_prod_symm _ ibb, integral_prod_symm _ ikb]
    simp [B, integral_mul_const]
  · rw [integral_prod_mul A B]
    exact congrArg₂ (· * ·) (integral_prod _ ik).symm (integral_prod_symm _ ik).symm

omit [IsProbabilityMeasure μ] in
/-- A supporting line to the exponential gives weighted Jensen directly at
a supplied upper bound on the mean attenuation. No division by the rate is needed. -/
theorem survival_jensen {k w f : X → ℝ} {a b : ℝ}
    (ik : Integrable k μ) (iw : Integrable w μ) (if' : Integrable f μ)
    (pk : ∀ x, 0 ≤ k x)
    (pt : ∀ x, ∃ r : ℝ, w x = k x * r ∧ k x * Real.exp (-a*r) ≤ f x)
    (mean : a * (∫ x, w x ∂μ) ≤ b * (∫ x, k x ∂μ)) :
    Real.exp (-b) * (∫ x, k x ∂μ) ≤ ∫ x, f x ∂μ := by
  have h := integral_mono ((minus (ik.const_mul (1+b)) (iw.const_mul a)).const_mul
    (Real.exp (-b))) if' (by
      intro x
      obtain ⟨r, hr, hf⟩ := pt x
      have e := Real.add_one_le_exp (-a*r - -b)
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at e
      change Real.exp (-b) * ((1+b)*k x - a*w x) ≤ f x
      rw [hr]
      exact le_trans (by convert mul_le_mul_of_nonneg_left e (pk x) using 1; ring) hf)
  rw [integral_const_mul, integral_sub (ik.const_mul _) (iw.const_mul _),
    integral_const_mul, integral_const_mul] at h
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) h

private theorem exponent_bound {q m w t : ℝ} (pq : 0 ≤ q) (hq : q ≤ 0.01)
    (lo : 2.54 ≤ m) (hi : m ≤ 2.71) (hw : w ≤ 27 + m^2) (pt : 0 ≤ t) :
    q*t/2*w ≤ 0.067*t*m := by
  have h : q*w ≤ 0.134*m := by
    calc
      q*w ≤ q*(27 + m^2) := mul_le_mul_of_nonneg_left hw pq
      _ ≤ 0.01*(27 + m^2) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ 0.134*m := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ m by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h pt]

/-- The instantaneous accepted reaction rate for two initial half populations.
The two survival factors need only satisfy the indicated one-sided estimates. -/
theorem rate_lower {k : X × Y → ℝ} {u : X → ℝ} {v : Y → ℝ} {q t : ℝ}
    (mk : Measurable k) (pk : ∀ z, 0 ≤ k z) (bk : ∀ z, k z ≤ 16.9)
    (lo : 2.54 ≤ ∫ z, k z ∂μ.prod ν) (hi : (∫ z, k z ∂μ.prod ν) ≤ 2.71)
    (second : (∫ z, k z ^ 2 ∂μ.prod ν) ≤ 27)
    (mu : Measurable u) (mv : Measurable v) (bu : ∀ x, u x ≤ 1) (bv : ∀ y, v y ≤ 1)
    (su : ∀ x, Real.exp (-(q*t/2)*(∫ y, k (x,y) ∂ν)) ≤ u x)
    (sv : ∀ y, Real.exp (-(q*t/2)*(∫ x, k (x,y) ∂μ)) ≤ v y)
    (pq : 0.009 ≤ q) (hq : q ≤ 0.01) (pt : 0 ≤ t) :
    0.005715 * Real.exp (-0.067*t) ≤
      q/4 * ∫ z, k z * u z.1 * v z.2 ∂μ.prod ν := by
  have bd (z) : ‖k z‖ ≤ 16.9 := by rw [Real.norm_eq_abs, abs_of_nonneg (pk z)]; exact bk z
  obtain ⟨iw, hw⟩ := selected_bound (μ := μ) (ν := ν) mk bd
  have ik : Integrable k (μ.prod ν) :=
    .of_bound mk.aestronglyMeasurable _ (Filter.Eventually.of_forall bd)
  have pu (x) := (Real.exp_pos _).le.trans (su x)
  have pv (y) := (Real.exp_pos _).le.trans (sv y)
  have iu := ik.mul_bdd (mu.comp measurable_fst).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun z => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (pu z.1)] using bu z.1)
  have iuv := iu.mul_bdd (mv.comp measurable_snd).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun z => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (pv z.2)] using bv z.2)
  have qp : 0 ≤ q := by linarith
  have h := survival_jensen ik iw iuv pk (by
    intro z
    refine ⟨(∫ y, k (z.1,y) ∂ν) + (∫ x, k (x,z.2) ∂μ), (mul_add _ _ _).symm, ?_⟩
    rw [mul_add, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (su _) (sv _) (Real.exp_pos _).le (pu _)) (pk z))
    (exponent_bound qp hq lo hi (hw.trans (add_le_add_left second _)) pt)
  have l := mul_le_mul pq lo (by norm_num) qp
  rw [neg_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg qp (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_right l (Real.exp_pos (-(0.067*t))).le]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
