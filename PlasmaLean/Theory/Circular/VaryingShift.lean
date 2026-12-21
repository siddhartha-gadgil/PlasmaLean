/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.ShiftExpansion
public import PlasmaLean.Theory.Circular.Polar

/-!
# Angular alignment along converging direction paths

Linearity makes the families jointly continuous in angle and direction.
All Taylor intermediate points stay uniformly close to the original angle.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Align
open Set Real Filter Polar
open scoped Topology Interval

variable {Z : ℝ → P} {v : P} {d b : P → ℝ → ℝ}

/-- A family linear in the direction is jointly continuous if each section is. -/
theorem joint {f : P → ℝ → ℝ} (hf : ∀ z, Continuous (f z))
    (hl : ∀ t, Lin (fun z => f z t)) : Continuous (fun u : P × ℝ => f u.1 u.2) := by
  have he : (fun u : P × ℝ => f u.1 u.2) =
      fun u => u.1.1 * f (1,0) u.2 + u.1.2 * f (0,1) u.2 := funext fun u => hl u.2 u.1
  rw [he]
  fun_prop

private theorem joint_deriv {f : P → ℝ → ℝ} (hf : ∀ z, ContDiff ℝ 1 (f z))
    (hl : ∀ t, Lin (fun z => f z t)) :
    Continuous (fun u : P × ℝ => deriv (f u.1) u.2) := by
  apply joint (f := fun z => deriv (f z)) (fun z => (hf z).continuous_deriv le_rfl)
  intro t z
  have he : f z = fun u => z.1 * f (1,0) u + z.2 * f (0,1) u := funext fun u => hl u z
  have hd (x : P) := ((hf x).differentiable one_ne_zero t).hasDerivAt
  dsimp only
  rw [he]
  exact (((hd (1,0)).const_mul z.1).fun_add ((hd (0,1)).const_mul z.2)).deriv

/-- Multiplication by the path parameter gives uniform smallness on the bracket. -/
theorem small_path {f : P → ℝ → ℝ} (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v))
    (hf : Continuous (fun u : P × ℝ => f u.1 u.2)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, |e*f (Z e) t| < δ := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall v 1).prod
    (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn hf.continuousOn
  have hsmall : ∀ᶠ e in 𝓝 (0:ℝ), |e| * M < δ :=
    (show ContinuousAt (fun e : ℝ => |e| * M) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    hZ.eventually (Metric.closedBall_mem_nhds v zero_lt_one)] with e he hz t ht
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (by simpa [norm_eq_abs] using hM (Z e,t) ⟨hz,ht⟩) (abs_nonneg e)) he

private theorem weighted_path {f w : P → ℝ → ℝ}
    (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v))
    (hd : Continuous (fun u : P × ℝ => d u.1 u.2))
    (hf : ContinuousOn (fun u : P × ℝ => f u.1 u.2) (univ ×ˢ Icc (-π) π))
    (hw : Continuous (fun u : P × ℝ => w u.1 u.2))
    (hm : ∀ᶠ e in 𝓝[≠] (0:ℝ), MapsTo (fun t => t+e*d (Z e) t) (Icc (-π) π) (Icc (-π) π))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, ∀ u ∈ [[t,t+e*d (Z e) t]],
      |f (Z e) u*w (Z e) t-f v t*w v t| < δ := by
  let K := Metric.closedBall v 1 ×ˢ Icc (-π) π ×ˢ Icc (-π) π
  have comp : IsCompact K := (isCompact_closedBall v 1).prod (isCompact_Icc.prod isCompact_Icc)
  have hc : ContinuousOn (fun z : P × ℝ × ℝ => f z.1 z.2.1 * w z.1 z.2.2) K := by
    apply ContinuousOn.mul
    · exact hf.comp (s := K) (continuous_fst.prodMk continuous_snd.fst).continuousOn
        (fun _ h => ⟨mem_univ _,h.2.1⟩)
    exact (hw.comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (comp.uniformContinuousOn_of_continuous hc) δ hδ
  filter_upwards [small_path hZ hd hη,hm,hZ.eventually (Metric.closedBall_mem_nhds v zero_lt_one),
    hZ.eventually (Metric.ball_mem_nhds v hη)] with e he hem hz hz' t ht u hu
  have hu' := uIcc_subset_Icc ht (hem ht) hu
  rw [← Real.dist_eq]
  apply h (Z e,u,t) ⟨hz,hu',ht⟩ (v,t,t) ⟨Metric.mem_closedBall_self zero_le_one,ht,ht⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨hz',?_⟩
  change dist (u,t) (t,t) < η
  rw [Prod.dist_eq,max_lt_iff]
  exact And.intro (by
    rw [dist_comm]
    refine (Real.dist_left_le_of_mem_uIcc hu).trans_lt ?_
    simpa [Real.dist_eq] using he t ht) (by simpa using hη)

/-- Small shifts stay in the physical bracket. -/
theorem varying_maps (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v)) (hd : ∀ z, ContDiff ℝ 2 (d z))
    (ld : ∀ t, Lin (fun z => d z t)) (hep : ∀ z, d z (-π) = 0 ∧ d z π = 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), MapsTo (fun t => t+e*d (Z e) t) (Icc (-π) π) (Icc (-π) π) := by
  have hc := joint_deriv (f := d) (fun z => (hd z).of_le (by norm_num)) ld
  filter_upwards [small_path (f := fun z => deriv (d z)) hZ hc zero_lt_one] with e he
  let φ := fun t => t+e*d (Z e) t
  let J := fun t => 1+e*deriv (d (Z e)) t
  have hj (t : ℝ) : HasDerivAt φ (J t) t :=
    (hasDerivAt_id' t).fun_add ((((hd (Z e)).differentiable (by norm_num) t).hasDerivAt).const_mul e)
  have hp (t) (ht : t ∈ Icc (-π) π) : 0 < J t := by
    unfold J
    linarith [(abs_lt.mp (he t ht)).1]
  have hmono : StrictMonoOn φ (Icc (-π) π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => (hj t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hj t).deriv]
    exact hp t (Ioo_subset_Icc_self ht)
  have hleft : φ (-π) = -π := by simp [φ,(hep (Z e)).1]
  have hright : φ π = π := by simp [φ,(hep (Z e)).2]
  have hmap : φ '' [[-π,π]] ⊆ Icc (-π) π := by
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
    rintro _ ⟨x,hx,rfl⟩
    have hl := hmono.monotoneOn (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
    have hr := hmono.monotoneOn hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
    exact ⟨by rwa [hleft] at hl,by rwa [hright] at hr⟩
  intro t ht
  exact hmap ⟨t,by rwa [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)],rfl⟩

/-- Small changes of coordinate preserve all continuous integrals on the
bracket when the density includes the angular Jacobian. -/
theorem varying_transport (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v)) (hd : ∀ z, ContDiff ℝ 2 (d z))
    (ld : ∀ t, Lin (fun z => d z t)) (hep : ∀ z, d z (-π) = 0 ∧ d z π = 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-π) π) →
      (∫ t in -π..π, f (t+e*d (Z e) t)*(1+e*deriv (d (Z e)) t)) = ∫ t in -π..π, f t := by
  filter_upwards [varying_maps hZ hd ld hep] with e he
  have hc := (hd (Z e)).continuous_deriv (by norm_num)
  let φ := fun t => t+e*d (Z e) t
  let J := fun t => 1+e*deriv (d (Z e)) t
  have hj (t : ℝ) : HasDerivAt φ (J t) t :=
    (hasDerivAt_id' t).fun_add ((((hd (Z e)).differentiable (by norm_num) t).hasDerivAt).const_mul e)
  have hleft : φ (-π) = -π := by simp [φ,(hep (Z e)).1]
  have hright : φ π = π := by simp [φ,(hep (Z e)).2]
  have hmap : φ '' [[-π,π]] ⊆ Icc (-π) π := by
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact he.image_subset
  intro f hf
  have hv := intervalIntegral.integral_comp_mul_deriv' (a := -π) (b := π) (fun t _ => hj t)
    (show ContinuousOn J [[-π,π]] from (continuous_const.add (continuous_const.mul hc)).continuousOn)
    (hf.mono hmap)
  rw [hleft,hright] at hv
  exact hv


/-- Composing the strength with the same angular shift preserves the
uniform first-derivative control needed for simple mirror persistence. -/
theorem varying_near_axis {A : ℝ → ℝ → ℝ}
    (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v)) (hd : ∀ z, ContDiff ℝ 2 (d z))
    (ld : ∀ t, Lin (fun z => d z t))
    (hm : ∀ᶠ e in 𝓝[≠] (0:ℝ), MapsTo (fun t => t+e*d (Z e) t) (Icc (-π) π) (Icc (-π) π))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |A e t - (2-cos t)| < δ ∧ ∃ v, HasDerivAt (A e) v t ∧ |v - sin t| < δ)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |A e (t+e*d (Z e) t) - (2-cos t)| < δ ∧
      ∃ v, HasDerivAt (fun z => A e (z+e*d (Z e) z)) v t ∧ |v - sin t| < δ := by
  have heps : 0 < δ/4 := by positivity
  have cd := joint (fun z => (hd z).continuous) ld
  have h1 := weighted_path hZ cd (f := fun _ => cos) (w := fun _ _ => 1)
    (continuous_cos.comp continuous_snd).continuousOn continuous_const hm heps
  have h2 := weighted_path hZ cd (f := fun _ => sin) (w := fun _ _ => 1)
    (continuous_sin.comp continuous_snd).continuousOn continuous_const hm heps
  have h3 := small_path (f := fun z => deriv (d z)) hZ
    (joint_deriv (f := d) (fun z => (hd z).of_le (by norm_num)) ld) heps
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
    constructor <;> linarith [abs_lt.mp he2.2,abs_le.mp (abs_sin_le_one (t+e*d (Z e) t))]
  have hv3 : |v*(e*deriv (d (Z e)) t)| < δ/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _)).trans_lt (by linarith [hder t ht])
  have hderiv : HasDerivAt (fun z => z+e*d (Z e) z) (1+e*deriv (d (Z e)) t) t :=
    (hasDerivAt_id' t).fun_add ((((hd (Z e)).differentiable (by norm_num)) t).hasDerivAt.const_mul e)
  refine ⟨_,hv.comp t hderiv,?_⟩
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp he2.1,abs_lt.mp hs,abs_lt.mp hv3]

/-- Uniform second-order expansion along a convergent family of directions.
Only the second-order coefficient uses the limiting direction. -/
theorem varying_expand {A : ℝ → ℝ → ℝ} {h c : ℝ → ℝ}
    (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v)) (hd : ∀ z, ContDiff ℝ 2 (d z))
    (ld : ∀ t, Lin (fun z => d z t))
    (hh : ContDiff ℝ 2 h) (hb : ∀ z, ContDiff ℝ 1 (b z)) (lb : ∀ t, Lin (fun z => b z t))
    (hc : ContinuousOn c (Icc (-π) π))
    (hm : ∀ᶠ e in 𝓝[≠] (0:ℝ), MapsTo (fun t => t+e*d (Z e) t) (Icc (-π) π) (Icc (-π) π))
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e t-h t-e*b (Z e) t)/e^2-c t| < δ)
    (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(A e (t+e*d (Z e) t)-h t-e*(b (Z e) t+deriv h t*d (Z e) t))/e^2-
        (c t+deriv (b v) t*d v t+deriv (deriv h) t*(d v t)^2/2)| < δ := by
  have heps : 0 < δ/4 := by positivity
  have cd := joint (fun z => (hd z).continuous) ld
  have h1 := weighted_path hZ cd (f := fun _ => c) (w := fun _ _ => 1)
    (hc.comp (s := (univ : Set P) ×ˢ Icc (-π) π) continuous_snd.continuousOn (fun _ h => h.2))
    continuous_const hm heps
  have h2 := weighted_path hZ cd (f := fun z => deriv (b z)) (w := d)
    (joint_deriv hb lb).continuousOn cd hm heps
  have hh' : ContDiff ℝ 1 (deriv h) := hh.deriv'
  have h3 := weighted_path hZ cd (f := fun _ => deriv (deriv h)) (w := fun z t => (d z t)^2/2)
    ((hh'.continuous_deriv le_rfl).comp continuous_snd).continuousOn
    ((cd.pow 2).div_const 2) hm heps
  filter_upwards [ha _ heps, self_mem_nhdsWithin, hm,h1,h2,h3] with e he hne hem hc' hb' hh'' t ht
  change e ≠ 0 at hne
  let u := t+e*d (Z e) t
  obtain ⟨r,hr,hrb⟩ := first (hb (Z e)) t u
  obtain ⟨s,hs,hsh⟩ := second hh t u
  have hu : u-t = e*d (Z e) t := by unfold u; ring
  rw [hu] at hrb hsh
  have ha' : |(A e u-h u-e*b (Z e) u)/e^2-c u| < δ/4 := he _ (hem ht)
  have heq : (A e u-h t-e*(b (Z e) t+deriv h t*d (Z e) t))/e^2-
        (c t+deriv (b v) t*d v t+deriv (deriv h) t*(d v t)^2/2) =
      (A e u-h u-e*b (Z e) u)/e^2-c u+(c u*1-c t*1)+
      (deriv (b (Z e)) r*d (Z e) t-deriv (b v) t*d v t)+
      (deriv (deriv h) s*((d (Z e) t)^2/2)-deriv (deriv h) t*((d v t)^2/2)) := by
    rw [hrb,hsh]
    field_simp
    ring
  rw [heq,abs_lt]
  constructor <;> linarith only [abs_lt.mp ha', abs_lt.mp (hc' t ht u right_mem_uIcc),
    abs_lt.mp (hb' t ht r hr), abs_lt.mp (hh'' t ht s hs)]

end PlasmaLean.Circular.Align
