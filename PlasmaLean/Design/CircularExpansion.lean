/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularRegularity
public import PlasmaLean.Theory.Circular.VaryingOrbit
public import PlasmaLean.Design.CircularPolarOrbit

/-! # Absolute second-order expansion of observables on a ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly}

def Expands (A : ℝ → ℝ → ℝ) (a b c : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
    |(A e t-a t-e*b t)/e^2-c t| < δ

def coeff (F : ℝ × Plane → ℝ) (x y : ℝ) (W : ℝ → Plane) (t : ℝ) :=
  let F₀ := fun w : ℝ × Plane => F w - F (w.1,0)
  let v := ((0:ℝ),displacement x y t)
  (1/2:ℝ) • fderiv ℝ (fderiv ℝ F₀) (t,0) v v + fderiv ℝ F (t,0) (0,W t)

theorem launch_limit {u : ℝ → Plane} {v : Plane} (hu : Tendsto u (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun e : ℝ => e • u e) (𝓝[≠] 0) (𝓝 (0:Plane)) := by
  have id' : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_smul] using id'.smul hu

private theorem displacement_limit (hh : IsHarmonic p) (hp : Seed.Fits p)
    {u : ℝ → Plane} {v : Plane} (hu : Tendsto u (𝓝[≠] 0) (𝓝 v))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖displacement (u e).1 (u e).2 t - displacement v.1 v.2 t‖ < δ := by
  have c (x y : ℝ) : Continuous (displacement x y) := continuous_iff_continuousAt.mpr
    fun t => (linearized hh hp x y t).continuousAt
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn (c 1 0).continuousOn
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn (c 0 1).continuousOn
  have ev := ((((continuous_fst.continuousAt.tendsto.comp hu).sub_const v.1).norm.mul_const M).add
    (((continuous_snd.continuousAt.tendsto.comp hu).sub_const v.2).norm.mul_const N)).eventually
    (gt_mem_nhds (show ‖v.1-v.1‖*M+‖v.2-v.2‖*N < δ by simpa using hd))
  filter_upwards [ev] with e he t ht
  have eq : displacement (u e).1 (u e).2 t - displacement v.1 v.2 t =
      ((u e).1-v.1) • displacement 1 0 t + ((u e).2-v.2) • displacement 0 1 t := by
    have z (w : Plane) : displacement w.1 w.2 t =
        w.1 • displacement 1 0 t + w.2 • displacement 0 1 t := polar_displacement t w
    rw [z (u e),z v,sub_smul,sub_smul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hN t ht) (norm_nonneg _))).trans_lt he

theorem varying_observable (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y : ℝ) {u : ℝ → Plane} (hu : Tendsto u (𝓝[≠] 0) (𝓝 (x,y))) (W : ℝ → Plane) (h0 : W 0 = 0) (dw : ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p x y t) t)
    (F : ℝ × Plane → ℝ)
    (hf : ∀ t, ContDiffAt ℝ 2 F (t,0)) :
    Continuous (coeff F x y W) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(F (t,g.u (e • u e) t)-F (t,0)-e*fderiv ℝ F (t,0)
        (0,displacement (u e).1 (u e).2 t))/e^2-coeff F x y W t| < δ := by
  let R := displacement x y
  have cr : Continuous R := continuous_iff_continuousAt.mpr
    fun t => (linearized hh hp x y t).continuousAt
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  let F₀ := fun w : ℝ × Plane => F w - F (w.1,0)
  let Z := fun t : ℝ => (t,(0:Plane))
  let V := fun t => ((0:ℝ),R t)
  have cz : Continuous Z := by unfold Z; fun_prop
  have cv : Continuous V := continuous_const.prodMk cr
  have h₀ (t : ℝ) : ContDiffAt ℝ 2 F₀ (Z t) :=
    (hf t).sub ((hf t).comp (f := fun w : ℝ × Plane => (w.1,0)) (Z t) (by fun_prop))
  have same (t : ℝ) (v : Plane) :
      fderiv ℝ F₀ (Z t) (0,v) = fderiv ℝ F (Z t) (0,v) := by
    have path : HasDerivAt (fun e : ℝ => (t,e • v)) ((0:ℝ),v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const v)
    have along (A : ℝ × Plane → ℝ) (hA : ContDiffAt ℝ 2 A (Z t)) :
        HasDerivAt (fun e : ℝ => A (t,e • v)) (fderiv ℝ A (Z t) (0,v)) 0 := by
      have h : DifferentiableAt ℝ A (t,(0:ℝ) • v) := by
        rw [zero_smul]; exact hA.differentiableAt (by norm_num)
      have hd := h.hasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (t,e • v)) 0 path
      rw [zero_smul] at hd
      exact hd
    exact (along F₀ (h₀ t)).unique ((along F (hf t)).sub_const (F (t,0)))
  let U := fun e => displacement (u e).1 (u e).2
  let T := fun e t => ((0:ℝ),U e t)
  have conv := displacement_limit hh hp hu
  have conv' (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, ‖T e t - V t‖ < δ := by
    filter_upwards [conv δ hd] with e he t ht
    simpa [T,V,R,U,Prod.norm_def,hd] using he t ht
  have ray := SecondFlow.varying_ray_second (f := F₀) (isCompact_Icc (a := -π) (b := π))
    cz.continuousOn cv.continuousOn conv' (fun t _ => h₀ t) (fun t _ => sub_self _)
  let C := fun t => (1/2:ℝ) • fderiv ℝ (fderiv ℝ F₀) (Z t) (V t) (V t)
  let D := fun t => fderiv ℝ F (Z t) (0,W t)
  refine ⟨?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have a : ContDiffAt ℝ 1 (fderiv ℝ F₀) (Z t) := (h₀ t).fderiv_right (by norm_num)
    have b := (a.continuousAt_fderiv one_ne_zero).comp (cz.continuousAt (x := t))
    have c := ((hf t).continuousAt_fderiv (by norm_num)).comp (f := Z) (x := t) cz.continuousAt
    exact ((continuousAt_const (y := (1/2:ℝ))).smul
      ((b.clm_apply cv.continuousAt).clm_apply cv.continuousAt)).add
      (c.clm_apply (continuousAt_const.prodMk_nhds cw.continuousAt))
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp π
  have lim := launch_limit hu
  let X := fun e : ℝ => g.u (e • u e)
  have hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), X e 0 = e • U e 0 ∧ ∀ t ∈ Icc (-π) π,
      HasDerivAt (X e) (speed p t (X e t)) t := by
    filter_upwards [lim.eventually g.solution] with e he
    rw [show U e 0 = u e from Prod.ext (Linear.start _ _).1 (Linear.start _ _).2]
    exact ⟨he.1,fun t ht => (he.2 t ht).1⟩
  have diff := SecondFlow.varying_orbit (f := speed p) hr K.coe_nonneg
    (fun t _ => (smooth_two hh hp t).1) (fun t => velocity_zero hp t)
    (fun t ht _ ha _ hb => (reg t ht).1.norm_sub_le ha hb)
    hs (fun δ hd => lim.eventually (g.small hh hp δ hd)) cr.continuousOn conv
    (Eventually.of_forall fun e t _ => first_solution hh hp _ _ t) h0 (fun t _ => dw t)
  have small (δ : ℝ) (hd : 0 < δ) : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖X e t‖ < δ ∧ ‖e • U e t‖ < δ := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn cr.continuousOn
    have h : ∀ᶠ e in 𝓝 (0:ℝ), ‖e‖*(1+M) < δ :=
      (continuousAt_id.norm.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using hd))
    filter_upwards [lim.eventually (g.small hh hp δ hd),conv 1 one_pos,
      h.filter_mono nhdsWithin_le_nhds] with e he h' es t ht
    refine ⟨he t ht,?_⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (U e t) (R t)).trans
      (add_le_add (h' t ht).le (hM t ht))) (norm_nonneg _)).trans_lt es
  have move := FlowVariation.moving_derivative (f := F) (Y := fun e t => e • U e t)
    2 isCompact_Icc (fun t _ => (hf t).of_le (by norm_num)) cw.continuousOn small diff
  intro δ hd
  filter_upwards [ray _ (half_pos hd),move _ (half_pos hd)] with e he h t ht
  have a := he t ht
  have b := h t ht
  rw [map_smul,show fderiv ℝ F₀ (Z t) (T e t) = fderiv ℝ F (Z t) (0,U e t) from same t (U e t),
    Real.norm_eq_abs,smul_eq_mul,inv_mul_eq_div,smul_eq_mul] at a
  rw [Real.norm_eq_abs,smul_eq_mul,inv_mul_eq_div] at b
  have eq : Z t + e • T e t = (t,e • U e t) := by simp [Z,T]
  rw [eq] at a
  change |(F (t,e • U e t) - F (t,0) - e*fderiv ℝ F (t,0) (0,U e t)) / e^2 - C t| < _ at a
  change |(F (t,X e t) - F (t,e • U e t)) / e^2 - D t| < _ at b
  have hs' := (abs_add_le _ _).trans_lt (add_lt_add a b)
  rw [add_halves] at hs'
  change |(F (t,X e t)-F (t,0)-e*fderiv ℝ F (t,0) (0,U e t))/e^2-(C t+D t)| < δ
  convert hs' using 2
  unfold U X
  ring

theorem observable_expands (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y : ℝ) (W : ℝ → Plane) (h0 : W 0 = 0) (dw : ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p x y t) t)
    (F : ℝ × Plane → ℝ)
    (hf : ∀ t, ContDiffAt ℝ 2 F (t,0)) :
    Continuous (coeff F x y W) ∧
      Expands (fun e t => F (t,g.ray x y e t)) (fun t => F (t,0))
        (fun t => fderiv ℝ F (t,0) (0,displacement x y t)) (coeff F x y W) := by
  exact g.varying_observable hh hp x y (u := fun _ => (x,y)) tendsto_const_nhds W h0 dw F hf

end PlasmaLean.Circular.Construction.Flow
