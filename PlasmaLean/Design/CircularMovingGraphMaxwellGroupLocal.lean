/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

theorem cut_limit {K : ℝ} {χ : ℝ → Space → ℝ} {d : Space → ℝ}
    (c : ∀ s, Continuous (χ s)) (k : ∀ s, HasCompactSupport (χ s))
    (cd : Continuous d) (kd : HasCompactSupport d)
    (l : ∀ x, Tendsto (fun s => χ s x) (𝓝[≠] 0) (𝓝 (d x)))
    (b : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ x, ‖χ s x‖ ≤ K)
    {u : ℝ → State} {v : State} (e : Tendsto u (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun s => cut (χ s) (u s)) (𝓝[≠] 0) (𝓝 (cut d v)) := by
  obtain ⟨D,hD⟩ := kd.exists_bound_of_continuous cd
  have a : Tendsto (fun s => cut (χ s) v) (𝓝[≠] 0) (𝓝 (cut d v)) := by
    refine l2lim (f:=fun s x => χ s x • v x) (Eventually.of_forall fun s =>
      cut_ae (c s) (k s) v) ?_ ((sq_int v).const_mul ((K+D)^2)) ?_
    · filter_upwards [cut_ae cd kd v] with x hx
      rw [hx]
      exact (l x).smul tendsto_const_nhds
    filter_upwards [b] with s hs
    filter_upwards [cut_ae cd kd v] with x hx
    rw [hx,← mul_pow,← sub_smul,norm_smul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hs x) (hD x)))
        (norm_nonneg _)) _
  have y : Tendsto (fun s => cut (χ s) (u s) - cut (χ s) v) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have q := ((e.sub_const v).norm.const_mul K)
    simp only [sub_self,norm_zero,mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [b] with s hs
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (cut (χ s) (u s)) (cut (χ s) v),Lp.coeFn_sub (u s) v,
      cut_ae (c s) (k s) (u s),cut_ae (c s) (k s) v] with x h i j m
    rw [h,i,Pi.sub_apply,Pi.sub_apply,j,m,← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _)
  simpa using y.add a

open scoped ContDiff

structure Weight (χ d : ℝ → Space → ℝ) (K : ℝ) : Prop where
  smooth : ∀ s, ContDiff ℝ ∞ (χ s)
  compact : ∀ s, HasCompactSupport (χ s)
  dc : ∀ s, Continuous (d s)
  dk : ∀ s, HasCompactSupport (d s)
  dt : ∀ s x, HasDerivAt (fun r => χ r x) (d s x) s
  bound : ∀ s x, ‖χ s x‖ ≤ K
  rate : ∀ s x, ‖d s x‖ ≤ K
  causal : ∀ s x, d s x ≤ -‖gradient (χ s) x‖

variable {χ d : ℝ → Space → ℝ} {K : ℝ}

theorem Weight.deriv (a : Weight χ d K) {u : ℝ → State} {v : State} {t : ℝ}
    (h : HasDerivAt u v t) :
    HasDerivAt (fun s => cut (χ s) (u s)) (cut (χ t) v + cut (d t) (u t)) t := by
  let f (s : ℝ) (x : Space) := s⁻¹ * (χ (t+s) x - χ t x)
  have cf (s) : Continuous (f s) :=
    continuous_const.mul ((a.smooth _).continuous.sub (a.smooth _).continuous)
  have kf (s) : HasCompactSupport (f s) :=
    ((a.compact _).sub (a.compact _)).mul_left
  have bf (s : ℝ) (hs : s ≠ 0) (x : Space) : ‖f s x‖ ≤ K := by
    have z := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r (_ : r ∈ (univ : Set ℝ)) => (a.dt r x).hasDerivWithinAt)
      (fun r _ => a.rate r x) (convex_univ) (mem_univ t) (mem_univ (t+s))
    rw [add_sub_cancel_left] at z
    unfold f
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hs),mul_comm]
    exact z
  have p := cut_limit (χ:=fun s => χ (t+s)) (fun s => (a.smooth _).continuous)
    (fun s => a.compact _) (a.smooth t).continuous (a.compact _)
    (fun x => by exact ((a.dt t x).continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (by have z : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 (t+0)) := (show Continuous (fun s : ℝ => t+s) by fun_prop).tendsto 0; rw [add_zero] at z; exact z))))
    (Eventually.of_forall fun s => a.bound _) h.tendsto_slope_zero
  have q := cut_limit cf kf (a.dc t) (a.dk t)
    (fun x => (a.dt t x).tendsto_slope_zero)
    (K:=K) (by filter_upwards [self_mem_nhdsWithin] with s hs; exact bf s hs) (tendsto_const_nhds (x:=u t))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (p.add q).congr'
  filter_upwards with s
  apply Lp.ext
  let w := s⁻¹ • (u (t+s) - u t)
  filter_upwards [Lp.coeFn_add (cut (χ (t+s)) w) (cut (f s) (u t)),
    cut_ae (a.smooth (t+s)).continuous (a.compact _) w,cut_ae (cf s) (kf s) (u t),
    Lp.coeFn_smul s⁻¹ (u (t+s) - u t),Lp.coeFn_sub (u (t+s)) (u t),
    Lp.coeFn_smul s⁻¹ (cut (χ (t+s)) (u (t+s)) - cut (χ t) (u t)),
    Lp.coeFn_sub (cut (χ (t+s)) (u (t+s))) (cut (χ t) (u t)),
    cut_ae (a.smooth (t+s)).continuous (a.compact _) (u (t+s)),
    cut_ae (a.smooth t).continuous (a.compact _) (u t)] with x i j m n o r y z l
  change (cut (χ (t+s)) w + cut (f s) (u t)) x = _
  rw [i,Pi.add_apply,j,m,r,Pi.smul_apply,y,Pi.sub_apply,z,l]
  unfold w f
  rw [n,Pi.smul_apply,o,Pi.sub_apply]
  module

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
