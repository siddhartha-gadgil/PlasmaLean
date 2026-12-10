/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSLinearSystem
public import PlasmaLean.Theory.Fields.CurvatureObstruction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Magnetic alignment along a meridian of an ideal interface

On an oriented toroidal sheet let a nonvanishing closed core field covector
have primitive longitudinal period and zero meridional period after normalization.
Each level of its circle-valued potential is a closed meridian with arclength
coordinate s, unit tangent (n × H)/|H|, length L and weight 1/|H|.
The exterior covector integrates to the signed enclosed current times μ.
The theorems below start on such a parametrized level. They prove a weighted
mean-value identity for the actual arclength integrals, collinearity somewhere
on every zero-current meridian, and quantitative conditions on a uniform
non-collinearity margin. The surface-wide corollary explicitly takes coarea
as input. The note sheet-alignment.md supplies the geometric fibration proof.
-/

public section
noncomputable section

namespace PlasmaLean.Stability.SheetAlignment

open Fields Fields.QSLinear Set MeasureTheory
open scoped RealInnerProductSpace

/-- Evaluation of the exterior field covector on the normalized level tangent.
The orientation is τ = (n × H)/|H|. -/
theorem level_tangent_projection (n H B : Space) (hH : H ≠ 0) :
    ‖H‖ * ⟪B, ‖H‖⁻¹ • cross n H⟫ = ⟪n, cross H B⟫ := by
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hH), one_mul]
  simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- For two tangent fields with a nonzero surface normal, vanishing signed
cross product gives a genuine scalar multiple of the nonzero core guide. -/
theorem collinear_of_zero_normal_cross {n H B : Space} (hn : n ≠ 0) (hH : H ≠ 0)
    (hnt : ⟪n, H⟫ = 0) (hnb : ⟪n, B⟫ = 0) (hg : ⟪n, cross H B⟫ = 0) :
    ∃ k : ℝ, B = k • H := by
  have hc : cross (cross B H) n = 0 := by
    rw [inner_coords] at hnt hnb
    apply space_ext <;> simp only [cross_apply_zero, cross_apply_one, cross_apply_two,
      PiLp.zero_apply]
    · linear_combination H 0 * hnb - B 0 * hnt
    · linear_combination H 1 * hnb - B 1 * hnt
    · linear_combination H 2 * hnb - B 2 * hnt
  obtain ⟨c, he⟩ := exists_smul_of_cross_eq_zero hn hc
  have hsign : ⟪n, cross B H⟫ = -⟪n, cross H B⟫ := by
    simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  rw [he, real_inner_smul_right, hg, neg_zero] at hsign
  have hz := (mul_eq_zero.mp hsign).resolve_right (inner_self_ne_zero' hn)
  exact exists_smul_of_cross_eq_zero hH (by simpa [hz] using he)

/-- On a single positive-length meridian, the signed determinant is exactly
its weighted average at an interior arclength. Here b(s)=β(τ) and h(s)=|H|. -/
theorem exists_meridian_weighted_mean {L : ℝ} {h b : ℝ → ℝ}
    (hL : 0 < L) (hh : Continuous h) (hp : ∀ s, 0 < h s) (hb : Continuous b) :
    ∃ s ∈ Ioo 0 L, (∫ t in 0..L, (h t)⁻¹) * (h s * b s) = ∫ t in 0..L, b t := by
  have hi : Continuous (fun t => (h t)⁻¹) := hh.inv₀ (fun s => (hp s).ne')
  obtain ⟨s, hs, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun r => ∫ t in 0..r, b t) b hL
    (intervalIntegral.differentiable_integral_of_continuous hb).continuous.continuousOn
    (fun s _ => (hb.integral_hasStrictDerivAt 0 s).hasDerivAt)
    (fun r => ∫ t in 0..r, (h t)⁻¹) (fun t => (h t)⁻¹)
    (intervalIntegral.differentiable_integral_of_continuous hi).continuous.continuousOn
    (fun s _ => (hi.integral_hasStrictDerivAt 0 s).hasDerivAt)
  simp only [intervalIntegral.integral_same, sub_zero] at he
  refine ⟨s, hs, ?_⟩
  calc
    _ = ((∫ t in 0..L, (h t)⁻¹) * b s) * h s := by ring
    _ = _ := by rw [he, mul_assoc, inv_mul_cancel₀ (hp s).ne', mul_one]

/-- A prescribed non-collinearity margin consumes an enclosed-current budget
on each meridian, including when the oriented current is negative. -/
theorem meridian_current_floor {L μ I σ : ℝ} {h b : ℝ → ℝ}
    (hL : 0 < L) (hh : Continuous h) (hp : ∀ s, 0 < h s) (hb : Continuous b)
    (hμ : 0 ≤ μ) (hI : (∫ s in 0..L, b s) = μ * I)
    (hmargin : ∀ s ∈ Ioo 0 L, σ ≤ |h s * b s|) :
    σ * (∫ s in 0..L, (h s)⁻¹) ≤ μ * |I| := by
  obtain ⟨s, hs, he⟩ := exists_meridian_weighted_mean hL hh hp hb
  have hi : Continuous (fun t => (h t)⁻¹) := hh.inv₀ (fun t => (hp t).ne')
  have hW := intervalIntegral.intervalIntegral_pos_of_pos_on (hi.intervalIntegrable 0 L)
    (fun t _ => inv_pos.mpr (hp t)) hL
  have ha := congrArg abs (he.trans hI)
  rw [abs_mul _ (h s * b s), abs_mul μ I, abs_of_nonneg hW.le, abs_of_nonneg hμ] at ha
  calc
    _ ≤ |h s * b s| * (∫ t in 0..L, (h t)⁻¹) := mul_le_mul_of_nonneg_right (hmargin s hs) hW.le
    _ = _ := by rw [mul_comm]; exact ha

/-- At zero enclosed current there is a point of vector collinearity on every
parametrized meridian, even when the exterior strength varies along it. -/
theorem zero_current_collinearity {L : ℝ} {n H B : ℝ → Space}
    (hL : 0 < L) (hH : ∀ s, H s ≠ 0) (hn : ∀ s, n s ≠ 0)
    (hHt : ∀ s, ⟪n s, H s⟫ = 0) (hBt : ∀ s, ⟪n s, B s⟫ = 0)
    (hmag : Continuous (fun s => ‖H s‖))
    (hb : Continuous (fun s => ⟪B s, ‖H s‖⁻¹ • cross (n s) (H s)⟫))
    (hperiod : (∫ s in 0..L, ⟪B s, ‖H s‖⁻¹ • cross (n s) (H s)⟫) = 0) :
    ∃ s ∈ Ioo 0 L, ∃ k : ℝ, B s = k • H s := by
  have hp (s : ℝ) : 0 < ‖H s‖ := norm_pos_iff.mpr (hH s)
  obtain ⟨s, hs, he⟩ := exists_meridian_weighted_mean hL hmag hp hb
  have hi : Continuous (fun s => ‖H s‖⁻¹) := hmag.inv₀ (fun s => (hp s).ne')
  have hW := intervalIntegral.intervalIntegral_pos_of_pos_on (hi.intervalIntegrable 0 L)
    (fun t _ => inv_pos.mpr (hp t)) hL
  have hz := (mul_eq_zero.mp (he.trans hperiod)).resolve_left hW.ne'
  rw [level_tangent_projection _ _ _ (hH s)] at hz
  exact ⟨s, hs, collinear_of_zero_normal_cross (hn s) (hH s) (hHt s) (hBt s) hz⟩

/-- Coarea in the circle phase has density W(c)=∮ds/|H|; integrating the
leafwise current bound gives σ area ≤ |μI| times the longitudinal period. -/
theorem surface_current_floor {P A μ I σ : ℝ} {W : ℝ → ℝ}
    (hP : 0 ≤ P) (hW : IntervalIntegrable W volume 0 P)
    (harea : (∫ c in 0..P, W c) = A)
    (hbound : ∀ c ∈ Icc 0 P, σ * W c ≤ μ * |I|) :
    σ * A ≤ μ * |I| * P := by
  have h := intervalIntegral.integral_mono_on hP (hW.const_mul σ)
    (intervalIntegrable_const (c := μ * |I|)) hbound
  rw [intervalIntegral.integral_const_mul, harea, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm P] at h
  exact h

/-- With outward normal n and II(X,Y)=⟨D_X Y,n⟩, the normal pressure derivative
jump at alignment equals twice the pressure jump times the normal curvature.
The inputs are the tangential Maxwell balance and its one-sided normal stresses.
The factors a,k allow either trace to be a scaled guide. -/
theorem aligned_taylor_coefficient {S C a k Δp μ dcore dvac : ℝ}
    (hS : 0 < S) (hμ : 0 < μ) (hjump : (k ^ 2 - a ^ 2) * S = 2 * μ * Δp)
    (hcore : μ * dcore = a ^ 2 * C) (hv : μ * dvac = k ^ 2 * C) :
    dvac - dcore = 2 * Δp * C / S := by
  apply (eq_div_iff hS.ne').mpr
  apply (mul_left_cancel₀ hμ.ne')
  linear_combination S * hv - S * hcore + C * hjump

/-- Differentiating tangency along a tangent field gives its ordinary normal
curvature, even if its alignment with H holds only at the point in question. -/
theorem normal_tension_at_scaled_trace {F H n : Space} {D Dn : Space →L[ℝ] Space}
    {a : ℝ} (hF : F = a • H) (ht : ⟪n, D F⟫ + ⟪Dn F, F⟫ = 0) :
    ⟪n, D F⟫ = a ^ 2 * (-⟪Dn H, H⟫) := by
  have he : ⟪Dn F, F⟫ = a ^ 2 * ⟪Dn H, H⟫ := by
    rw [hF, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he] at ht
  linarith

/-- Local physical Taylor scalar for two curl-free bulk fields and constant
pressures. Dn is the derivative of the outward surface normal on tangent
directions. The two tangency inputs are obtained by differentiating n·B=0
along each surface trace; the fields may be represented by one-sided C¹ jets. -/
theorem aligned_vacuum_taylor {H n x : Space} {core vac : Space → Space}
    {Dc Dv Dn : Space →L[ℝ] Space} {μ a k Δp : ℝ} (hμ : 0 < μ) (hH : H ≠ 0)
    (hc : HasFDerivAt core Dc x) (hv : HasFDerivAt vac Dv x)
    (hcc : Vacuum.curlOp Dc = 0) (hvc : Vacuum.curlOp Dv = 0)
    (hcs : core x = a • H) (hvs : vac x = k • H)
    (hct : ⟪n, Dc (core x)⟫ + ⟪Dn (core x), core x⟫ = 0)
    (hvt : ⟪n, Dv (vac x)⟫ + ⟪Dn (vac x), vac x⟫ = 0)
    (hj : ‖vac x‖ ^ 2 - ‖core x‖ ^ 2 = 2 * μ * Δp) :
    (⟪n, gradient (fun y => ‖vac y‖ ^ 2 / 2) x⟫ -
      ⟪n, gradient (fun y => ‖core y‖ ^ 2 / 2) x⟫) / μ =
        2 * Δp * (-⟪Dn H, H⟫) / ‖H‖ ^ 2 := by
  rw [Vacuum.gradient_halfNormSq_eq hv hvc, Vacuum.gradient_halfNormSq_eq hc hcc, sub_div]
  simp only [hcs, hvs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hj
  apply aligned_taylor_coefficient (a := a) (k := k) (μ := μ)
    (sq_pos_of_pos (norm_pos_iff.mpr hH)) hμ (by nlinarith only [hj])
  · rw [mul_comm μ, div_mul_cancel₀ _ hμ.ne']
    exact normal_tension_at_scaled_trace hcs hct
  · rw [mul_comm μ, div_mul_cancel₀ _ hμ.ne']
    exact normal_tension_at_scaled_trace hvs hvt

end PlasmaLean.Stability.SheetAlignment
