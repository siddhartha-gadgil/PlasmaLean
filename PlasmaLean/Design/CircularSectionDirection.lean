/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothChart

/-! # Orientation of small polar section points in the original coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

private theorem project_error (x y : Plane) (t : ℝ) :
    (x.1*cos t-x.2*sin t) - (y.1*cos t-y.2*sin t) ≤ 2*‖x-y‖ := by
  have b (v a : ℝ) (hv : |v| ≤ ‖x-y‖) (ha : |a| ≤ 1) : |v*a| ≤ ‖x-y‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hv
  have f := b (x.1-y.1) (cos t) (norm_fst_le (x-y)) (abs_cos_le_one t)
  have g := b (x.2-y.2) (sin t) (norm_snd_le (x-y)) (abs_sin_le_one t)
  linarith [(abs_le.mp f).2,(abs_le.mp g).1]

private theorem ellipse_direction {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t : ℝ) :
    min A B ≤ (ellipse A B t).1*cos t - (ellipse A B t).2*sin t ∧
    ‖ellipse A B t‖ ≤ max A B := by
  simp only [ellipse,ellipseX,ellipseY,Prod.norm_def,Real.norm_eq_abs]
  constructor
  · have e : min A B * (sin t ^2 + cos t ^2) = min A B := by rw [sin_sq_add_cos_sq,mul_one]
    linarith [mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg (cos t)),
      mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg (sin t))]
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hA,abs_of_pos hB]
  exact max_le_max (mul_le_of_le_one_right hA.le (abs_cos_le_one _))
    (mul_le_of_le_one_right hB.le (abs_sin_le_one _))

theorem section_direction {A B : ℝ} (e : OpenPartialHomeomorph Plane Plane)
    (h0 : e 0 = 0)
    (d : HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ s t u : ℝ, s ≠ 0 → 0 < u →
      e z = s • polarPoint A B (t,u) → 0 < s * (z.1*cos t - z.2*sin t) := by
  let m := min A B
  let M := max A B
  have hm : 0 < m := by unfold m; positivity
  have hM : 0 < M := by unfold M; positivity
  have close := d.hasFDerivAt.isLittleO.bound (by positivity : 0 < m/(8*M))
  have near := d.hasFDerivAt.isLittleO.bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [close,near] with z h k s t u hs hu eq
  simp only [h0,sub_zero,ContinuousLinearMap.id_apply] at h k
  obtain ⟨dir,size⟩ := ellipse_direction hA hB t
  let a := s * √u
  have ha : a ≠ 0 := mul_ne_zero hs (sqrt_pos.mpr hu).ne'
  rw [polarPoint,smul_smul] at eq
  change e z = a • ellipse A B t at eq
  have zbound : ‖z‖ ≤ 2*(|a| * M) := by
    have b : ‖e z‖ ≤ |a| * M := by
      rw [eq,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left size (abs_nonneg _)
    linarith [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans k)).1]
  have err : ‖e z-z‖ ≤ m*|a|/4 := by
    refine h.trans ((mul_le_mul_of_nonneg_left zbound (by positivity : 0 ≤ m/(8*M))).trans_eq ?_)
    field_simp
    ring
  have proj : |((e z).1*cos t-(e z).2*sin t)-(z.1*cos t-z.2*sin t)| ≤ m*|a|/2 := by
    apply abs_le.mpr
    have h₁ := project_error (e z) z t
    have h₂ := project_error z (e z) t
    rw [norm_sub_rev] at h₂
    constructor <;> linarith
  have diff := mul_le_mul_of_nonneg_left proj (abs_nonneg a)
  rw [← abs_mul,← mul_div_assoc,← mul_assoc, mul_comm |a| m,mul_assoc m,abs_mul_abs_self] at diff
  have pos : 0 < a*(z.1*cos t-z.2*sin t) := by
    have b := (abs_le.mp diff).2
    rw [eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul] at b
    have pos := mul_pos (sq_pos_of_ne_zero ha) hm
    linarith [mul_le_mul_of_nonneg_left dir (sq_nonneg a)]
  apply (mul_pos_iff_of_pos_left (sqrt_pos.mpr hu)).mp
  unfold a at pos
  linarith

end PlasmaLean.Circular.Construction.Flow
