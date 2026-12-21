/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Align
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Uniform expansions after mirror alignment

Taylor's theorem and compactness control all intermediate points in
the two expansions at the shifted angle.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Align
open Set Real Filter
open scoped Topology Interval

/-- Mean-value formula on the unoriented segment. -/
theorem first {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (t u : ℝ) :
    ∃ v ∈ [[t,u]], b u = b t + deriv b v * (u-t) := by
  rcases eq_or_ne t u with rfl|hne
  · exact ⟨t,left_mem_uIcc,by simp⟩
  obtain ⟨v,hv,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) hne hb.contDiffOn
  refine ⟨v,uIoo_subset_uIcc_self hv,?_⟩
  simp at h
  linarith

/-- Second-order formula with a Lagrange intermediate point. -/
theorem second {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (t u : ℝ) :
    ∃ v ∈ [[t,u]], h u = h t + deriv h t * (u-t) + deriv (deriv h) v * (u-t)^2/2 := by
  rcases eq_or_ne t u with rfl|hne
  · exact ⟨t,left_mem_uIcc,by simp⟩
  obtain ⟨v,hv,hv'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hh.contDiffOn
  refine ⟨v,uIoo_subset_uIcc_self hv,?_⟩
  have hd := ((hh.differentiable (by norm_num)) t).derivWithin
    (uniqueDiffOn_uIcc hne t left_mem_uIcc)
  norm_num [taylorWithinEval_succ,iteratedDerivWithin_one,hd,
    iteratedDeriv_succ,Nat.factorial] at hv'
  linarith

private theorem small {d : ℝ → ℝ} (hd : ContinuousOn d (Icc (-π) π))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, |e*d t| < δ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hsmall : ∀ᶠ e in 𝓝 (0:ℝ), |e| * M < δ :=
    (show ContinuousAt (fun e : ℝ => |e| * M) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hsmall] with e he t ht
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (by simpa [norm_eq_abs] using hM t ht) (abs_nonneg e)) he

private theorem weighted {d f w : ℝ → ℝ}
    (hd : ContinuousOn d (Icc (-π) π)) (hf : ContinuousOn f (Icc (-π) π))
    (hw : ContinuousOn w (Icc (-π) π))
    (hm : ∀ᶠ e in 𝓝 (0:ℝ), MapsTo (fun t => t+e*d t) (Icc (-π) π) (Icc (-π) π))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, ∀ v ∈ [[t,t+e*d t]], |(f v-f t)*w t| < δ := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 * w z.2)
      (Icc (-π) π ×ˢ Icc (-π) π) :=
    (hf.comp (s := Icc (-π) π ×ˢ Icc (-π) π) continuous_fst.continuousOn (fun _ h => h.1)).mul
      (hw.comp (s := Icc (-π) π ×ˢ Icc (-π) π) continuous_snd.continuousOn (fun _ h => h.2))
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) δ hδ
  filter_upwards [small hd hη,hm] with e he hem t ht v hv
  have hv' := uIcc_subset_Icc ht (hem ht) hv
  rw [sub_mul,← Real.dist_eq]
  apply h (v,t) ⟨hv',ht⟩ (t,t) ⟨ht,ht⟩
  rw [Prod.dist_eq,dist_self,max_lt_iff,dist_comm]
  refine ⟨(Real.dist_left_le_of_mem_uIcc hv).trans_lt ?_, hη⟩
  simpa [Real.dist_eq] using he t ht

/-- Uniform second-order expansion after a small angular displacement. -/
theorem expand {A : ℝ → ℝ → ℝ} {h b c d : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hb : ContDiff ℝ 1 b)
    (hc : ContinuousOn c (Icc (-π) π)) (hd : ContinuousOn d (Icc (-π) π))
    (hm : ∀ᶠ e in 𝓝 (0:ℝ), MapsTo (fun t => t+e*d t) (Icc (-π) π) (Icc (-π) π))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e t-h t-e*b t)/e^2-c t| < δ)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e (t+e*d t)-h t-e*(b t+deriv h t*d t))/e^2-
        (c t+deriv b t*d t+deriv (deriv h) t*(d t)^2/2)| < δ := by
  have heps : 0 < δ/4 := by positivity
  have h1 := weighted hd hc (w := fun _ => 1) continuousOn_const hm heps
  have h2 := weighted hd (hb.continuous_deriv le_rfl).continuousOn hd hm heps
  have hh' : ContDiff ℝ 1 (deriv h) := hh.deriv'
  have hw : ContinuousOn (fun t => (d t)^2/2) (Icc (-π) π) := by fun_prop
  have h3 := weighted hd (hh'.continuous_deriv le_rfl).continuousOn hw hm heps
  filter_upwards [ha _ heps, self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds,
    h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    h3.filter_mono nhdsWithin_le_nhds] with e he hne hem hc' hb' hh'' t ht
  change e ≠ 0 at hne
  let u := t+e*d t
  obtain ⟨v,hv,hvb⟩ := first hb t u
  obtain ⟨w',hw',hwh⟩ := second hh t u
  have hu : u-t = e*d t := by unfold u; ring
  rw [hu] at hvb hwh
  have ha' : |(A e u-h u-e*b u)/e^2-c u| < δ/4 := he _ (hem ht)
  have heq : (A e u-h t-e*(b t+deriv h t*d t))/e^2-
        (c t+deriv b t*d t+deriv (deriv h) t*(d t)^2/2) =
      (A e u-h u-e*b u)/e^2-c u+(c u-c t)*1+
      (deriv b v-deriv b t)*d t+
      (deriv (deriv h) w'-deriv (deriv h) t)*((d t)^2/2) := by
    rw [hvb,hwh]
    field_simp
    ring
  rw [heq]
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp ha', abs_lt.mp (hc' t ht u right_mem_uIcc),
    abs_lt.mp (hb' t ht v hv), abs_lt.mp (hh'' t ht w' hw')]

/-- Composing the strength with the same angular shift preserves the
uniform first-derivative control needed for simple mirror persistence. -/
theorem near_axis {A : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (hd : ContDiff ℝ 2 d)
    (hm : ∀ᶠ e in 𝓝 (0:ℝ), MapsTo (fun t => t+e*d t) (Icc (-π) π) (Icc (-π) π))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |A e t - (2-cos t)| < δ ∧ ∃ v, HasDerivAt (A e) v t ∧ |v - sin t| < δ)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |A e (t+e*d t) - (2-cos t)| < δ ∧
      ∃ v, HasDerivAt (fun z => A e (z+e*d z)) v t ∧ |v - sin t| < δ := by
  have heps : 0 < δ/4 := by positivity
  have h1 := weighted hd.continuous.continuousOn continuous_cos.continuousOn
    (w := fun _ => 1) continuousOn_const hm heps
  have h2 := weighted hd.continuous.continuousOn continuous_sin.continuousOn
    (w := fun _ => 1) continuousOn_const hm heps
  have h3 := small (hd.continuous_deriv (by norm_num)).continuousOn heps
  filter_upwards [ha _ (lt_min heps (by norm_num : (0:ℝ) < 1)),hm,h1,h2,h3] with
    e he hem hcos hsin hder t ht
  obtain ⟨he1,v,hv,he2⟩ := he _ (hem ht)
  have hc := hcos t ht _ right_mem_uIcc
  have hs := hsin t ht _ right_mem_uIcc
  simp only [mul_one] at hc hs
  simp only [lt_min_iff] at he1 he2
  constructor
  · rw [abs_lt]
    constructor <;> linarith [abs_lt.mp he1.1,abs_lt.mp hc]
  have hv2 : |v| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp he2.2,abs_le.mp (abs_sin_le_one (t+e*d t))]
  have hv3 : |v*(e*deriv d t)| < δ/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _)).trans_lt (by linarith [hder t ht])
  have hderiv : HasDerivAt (fun z => z+e*d z) (1+e*deriv d t) t :=
    (hasDerivAt_id' t).fun_add (((hd.differentiable (by norm_num)) t).hasDerivAt.const_mul e)
  refine ⟨_,hv.comp t hderiv,?_⟩
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp he2.1,abs_lt.mp hs,abs_lt.mp hv3]

end PlasmaLean.Circular.Align
