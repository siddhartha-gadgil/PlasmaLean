/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeAverage

/-! # A one-sided Sobolev bound from inward averages -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift

open Set Fields Filter Topology Metric MeasureTheory
open CoilControl.Newtonian Forms Fields.QSRank

namespace Cone

variable {b f : Space → ℝ} {r : ℝ} {U : Set Space}


open scoped RealInnerProductSpace

private theorem pair {μ : Measure Space} {v w : Space → ℝ}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, v x * w x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

/-- An average at radius t² costs at most a constant times t⁻³. -/
theorem average_bound (mf : MemLp f 2 (volume.restrict U))
    (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Space) (t : ℝ), 0 < t →
      ‖average U f b y (t^2)‖ ≤ C / t^3 := by
  let B := (∫ z, b z ^ 2) * ∫ x in U, f x ^ 2
  have pB : 0 ≤ B := mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro y t pt
  let g := scaled b y (t^2)
  have mg : MemLp g 2 volume := (scaled_reg cb y _).continuous.memLp_of_hasCompactSupport
    (scaled_compact kb y (by positivity))
  have ms := mg.restrict U
  have a : (∫ x in U, g x * f x)^2 ≤ (∫ x in U, g x * g x) * (∫ x in U, f x * f x) := by
    rw [← pair ms mf,← pair ms ms,← pair mf mf,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have w : (∫ x in U, g x * g x) ≤ ∫ x, g x * g x :=
    setIntegral_le_integral (mg.integrable_mul mg) (Eventually.of_forall fun _ => mul_self_nonneg _)
  have q : (∫ x, g x * g x) = (t^2)⁻¹^3 * ∫ z, b z ^ 2 := by
    rw [← scaled_mass (fun z => b z^2) y (by positivity : 0 < t^2),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold g scaled
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt pB]
  refine a.trans ((mul_le_mul_of_nonneg_right (w.trans_eq q)
    (integral_nonneg fun x => mul_self_nonneg (f x))).trans_eq ?_)
  simp only [B,sq]
  field_simp

/-- A uniform set of directions from each target point, through the
small scales that enter the inward averages. -/
def Fits (U S : Set Space) (b : Space → ℝ) (R : ℝ) :=
  ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ R → ∀ z ∈ tsupport b, y + t^2 • z ∈ U

variable {K S : Set Space} {R : ℝ}

private theorem step {n : ℕ} (cp : IsCompact K) (inc : U ⊆ K)
    (hf : WindowH U (n+1) f) (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b)
    (fits : Fits U S b R) :
    ∃ u : Fin 3 → Space → ℝ, (∀ i, WindowH U n (u i)) ∧
      ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ R →
      HasDerivAt (average U f b y) (∑ i, average U (u i) (axis b i) y (t^2)) (t^2) := by
  choose u m d using fun i => hf.2 (unitAxis i)
  have mf := hf.mem K cp
  rw [inter_eq_self_of_subset_left inc] at mf
  exact ⟨u,m,fun y hy t p l => average_deriv cp inc mf d cb kb y (by positivity) (fits y hy t p l)⟩


private theorem base {n : ℕ} (cp : IsCompact K) (inc : U ⊆ K) (hf : WindowH U n f)
    (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Space) (t : ℝ), 0 < t →
      ‖average U f b y (t^2)‖ ≤ C / t^3 := by
  have mf := hf.mem K cp
  rw [inter_eq_self_of_subset_left inc] at mf
  exact average_bound mf cb kb

private theorem first (cp : IsCompact K) (inc : U ⊆ K) (hf : WindowH U 1 f)
    (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b) (pR : 0 < R) (fits : Fits U S b R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ R →
      ‖average U f b y (t^2)‖ ≤ C / t := by
  obtain ⟨M,pM,hM⟩ := base cp inc hf cb kb
  obtain ⟨u,m,d⟩ := step (n := 0) cp inc hf cb kb fits
  choose C pC bound using fun i => base cp inc (m i) (axis_reg cb i)
    (kb.of_isClosed_subset (isClosed_tsupport _) (axis_sub b i))
  let L := 2 * ∑ i, C i
  have pL : 0 ≤ L := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => pC i)
  refine ⟨L+M/R^2,by positivity,?_⟩
  intro y hy t pt ht
  let g := fun s : ℝ => average U f b y ((s⁻¹)^2)
  let dg := fun s : ℝ => (2*s⁻¹*(-1/s^2)) *
    (∑ i, average U (u i) (axis b i) y ((s⁻¹)^2))
  have p (s) (hs : s ∈ Icc R⁻¹ t⁻¹) : 0 < s := (inv_pos.mpr pR).trans_le hs.1
  have diff (s) (hs : s ∈ Icc R⁻¹ t⁻¹) :
      HasDerivWithinAt g (dg s) (Icc R⁻¹ t⁻¹) s := by
    have ps := p s hs
    have le : s⁻¹ ≤ R := by simpa using one_div_le_one_div_of_le (inv_pos.mpr pR) hs.1
    have a := (d y hy s⁻¹ (inv_pos.mpr ps) le).scomp s
      (((hasDerivAt_id' s).inv ps.ne').pow 2)
    simpa [Function.comp_def,smul_eq_mul,g,dg] using a.hasDerivWithinAt (s := Icc R⁻¹ t⁻¹)
  have bd (s) (hs : s ∈ Icc R⁻¹ t⁻¹) : ‖dg s‖ ≤ L := by
    have ps := p s hs
    unfold dg
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => bound i y s⁻¹ (inv_pos.mpr ps))) (norm_nonneg _)).trans_eq ?_
    rw [← Finset.sum_div,norm_mul,norm_mul,norm_div,norm_neg,norm_one,
      Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (inv_pos.mpr ps).le]
    norm_num [L]
    field_simp
  have le := one_div_le_one_div_of_le pt ht
  simp only [one_div] at le
  have a := (convex_Icc R⁻¹ t⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le diff bd
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  simp only [g,inv_inv,Real.norm_of_nonneg (sub_nonneg.mpr le)] at a
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add a (hM y R pR)).trans ?_)
  have l := div_le_div_of_nonneg_left (div_nonneg pM (sq_nonneg R)) pt ht
  rw [add_div]
  refine add_le_add ?_ (le_trans (le_of_eq ?_) l)
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) pL
  · field_simp


theorem average_uniform (cp : IsCompact K) (inc : U ⊆ K) (hf : WindowH U 2 f)
    (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b) (pR : 0 < R) (fits : Fits U S b R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ R →
      ‖average U f b y (t^2)‖ ≤ C := by
  obtain ⟨M,pM,hM⟩ := base cp inc hf cb kb
  obtain ⟨u,m,d⟩ := step (n := 1) cp inc hf cb kb fits
  choose C pC bound using fun i => first cp inc (m i) (axis_reg cb i)
    (kb.of_isClosed_subset (isClosed_tsupport _) (axis_sub b i)) pR
    (fun y hy t pt ht z hz => fits y hy t pt ht z (axis_sub b i hz))
  let L := 2 * ∑ i, C i
  have pL : 0 ≤ L := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => pC i)
  refine ⟨L*R+M/R^3,by positivity,?_⟩
  intro y hy t pt ht
  let g := fun s : ℝ => average U f b y (s^2)
  let dg := fun s : ℝ => (2*s) * (∑ i, average U (u i) (axis b i) y (s^2))
  have diff (s) (hs : s ∈ Icc t R) : HasDerivWithinAt g (dg s) (Icc t R) s := by
    have a := (d y hy s (pt.trans_le hs.1) hs.2).scomp (h := fun z : ℝ => z^2) s ((hasDerivAt_id' s).pow 2)
    simpa [Function.comp_def,smul_eq_mul,g,dg] using a.hasDerivWithinAt (s := Icc t R)
  have bd (s) (hs : s ∈ Icc t R) : ‖dg s‖ ≤ L := by
    have ps := pt.trans_le hs.1
    unfold dg
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => bound i y hy s ps hs.2)) (norm_nonneg _)).trans_eq ?_
    rw [← Finset.sum_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*s)]
    unfold L
    field_simp
  have a := (convex_Icc t R).norm_image_sub_le_of_norm_hasDerivWithin_le diff bd
    (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)
  rw [norm_sub_rev t R,Real.norm_of_nonneg (sub_nonneg.mpr ht)] at a
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ pt.le) pL)) (hM y R pR))

/-- One-sided local H² embeds in L∞ on every smaller window from which
a common inward averaging cone fits. No extension across the face is used. -/
theorem window_bound (cp : IsCompact K) (inc : U ⊆ K) (mu : MeasurableSet U)
    (hf : WindowH U 2 f) (cb : ContDiff ℝ 2 b) (kb : HasCompactSupport b)
    (off : ∀ z, 1 ≤ ‖z‖ → b z = 0) (mass : 0 < ∫ z, b z)
    (pR : 0 < R) (fits : Fits U S b R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂volume.restrict U, y ∈ S → ‖f y‖ ≤ C := by
  obtain ⟨C,pc,bd⟩ := average_uniform cp inc hf cb kb pR fits
  have mf := hf.mem K cp
  rw [inter_eq_self_of_subset_left inc] at mf
  have l := ((memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr mf).locallyIntegrable
    (by norm_num)
  refine ⟨C / (∫ z, b z),div_nonneg pc mass.le,?_⟩
  filter_upwards [ae_restrict_of_ae (scaled_ae cb.continuous off l),ae_restrict_mem mu]
    with y hy uy sy
  rw [indicator_of_mem uy] at hy
  have t : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [nhdsWithin]
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · simpa [nhdsWithin] using (continuousWithinAt_id (x := (0:ℝ)) (s := Ioi 0)).tendsto.pow 2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sq_pos_of_pos ht
  have a := (hy.comp t).norm
  rw [norm_mul,Real.norm_of_nonneg mass.le] at a
  rw [le_div_iff₀ mass]
  apply le_of_tendsto a
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pR).filter_mono nhdsWithin_le_nhds]
    with t pt lt
  refine le_trans (le_of_eq ?_) (bd y sy t pt lt.le)
  unfold average
  rw [← integral_indicator mu]
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ U <;> simp [h,mul_comm]

end Cone
end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
