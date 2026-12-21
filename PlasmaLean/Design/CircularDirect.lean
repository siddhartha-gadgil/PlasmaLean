/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularTransfer
public import PlasmaLean.Design.CircularFieldInput

/-! # Leading transverse perturbations on the reference ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real
open Set Harmonic Axis Filter Topology

private theorem vanishing {T : ℝ} {j : ℕ} (hj : 0 < j) {B : ℝ → Euclid3}
    {D : ℝ → ℝ → Euclid3} (cb : ContinuousOn B (Icc (-T) T))
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • D e t - B t‖ < δ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T, ‖D e t‖ < δ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cb
  have h : Continuous (fun e : ℝ => ‖e^j‖ * (1+M)) := by fun_prop
  have ht := (h.continuousAt (x := 0)).eventually (gt_mem_nhds
    (show ‖(0:ℝ)^j‖ * (1+M) < δ by simpa [zero_pow hj.ne'] using hd))
  filter_upwards [lim 1 one_pos,ht.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e he hsmall hn t htm
  have hle := (norm_le_norm_sub_add ((e^j)⁻¹ • D e t) (B t)).trans
    (add_le_add (he t htm).le (hM t htm))
  have bound := mul_le_mul_of_nonneg_left hle (norm_nonneg (e^j))
  rw [← norm_smul, smul_inv_smul₀ (pow_ne_zero j hn)] at bound
  exact bound.trans_lt hsmall

/-- The three field evaluations on the old ray on any compact time interval. -/
theorem field_inputs {T : ℝ} {p q : Poly} (g : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y : ℝ) {j : ℕ} (hj : 0 < j)
    {B : ℝ → Euclid3} (cb : ContinuousOn B (Icc (-T) T)) (hb : ∀ t, angular t (B t) = 0)
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (field q (t,g.ray x y e t) - field p (t,g.ray x y e t)) - B t‖ < δ) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (speed q t (g.ray x y e t) - speed p t (g.ray x y e t)) -
        (radial t (B t)/(2-cos t), B t 2/(2-cos t))‖ < δ) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      |(arcAt q (t,g.ray x y e t) - g.length x y e t) / e^j - 0| < δ) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      |(magAt q (t,g.ray x y e t) - g.strength x y e t) / e^j - 0| < δ) := by
  let R := g.ray x y
  let D := fun e t => field q (t,R e t) - field p (t,R e t)
  let X := fun e t => (R e t, D e t)
  let Y := fun e t => (R e t, (0:Euclid3))
  let V := fun t => ((0:Plane),B t)
  have cv : ContinuousOn V (Icc (-T) T) := continuousOn_const.prodMk cb
  have small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖X e t‖ < δ ∧ ‖Y e t‖ < δ := by
    intro δ hd
    filter_upwards [g.ray_small hh hp x y δ hd,vanishing (D := D) hj cb lim δ hd]
      with e he hv t ht
    simp only [X,Y,Prod.norm_def,max_lt_iff,norm_zero]
    have hu := he t ht
    rw [Prod.norm_def,max_lt_iff] at hu
    exact ⟨⟨hu,hv t ht⟩,hu,hd⟩
  have hlim : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ‖(e^j)⁻¹ • (X e t - Y e t) - V t‖ < δ := by
    intro δ hd
    filter_upwards [lim δ hd] with e he t ht
    simp only [X,Y,V,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      sub_self,smul_zero,norm_zero,sub_zero,max_lt_iff]
    exact ⟨hd,he t ht⟩
  have hpush (t : ℝ) := pushed hh hp t
  have xq (e t : ℝ) : pushedSpeed p (t,X e t) = speed q t (R e t) := by
    simp only [pushedSpeed,X,D,add_sub_cancel]
    rfl
  have yp (e t : ℝ) : pushedSpeed p (t,Y e t) = speed p t (R e t) := by
    simp only [pushedSpeed,Y,add_zero]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro δ hd
    filter_upwards [FlowVariation.moving_derivative j isCompact_Icc
      (fun t _ => (hpush t).1) cv small hlim δ hd] with e he t ht
    have v := he t ht
    unfold V at v
    rw [xq,yp,((hpush t).2.2.2 _ (hb t)).1] at v
    exact v
  · intro δ hd
    filter_upwards [FlowVariation.moving_derivative j isCompact_Icc
      (fun t _ => (hpush t).2.2.1) cv small hlim δ hd] with e he t ht
    have v := he t ht
    unfold V at v
    rw [((hpush t).2.2.2 _ (hb t)).2.2,Real.norm_eq_abs,smul_eq_mul,inv_mul_eq_div] at v
    simp only [pushedArc,xq,yp] at v
    exact v
  · intro δ hd
    filter_upwards [FlowVariation.moving_derivative j isCompact_Icc
      (fun t _ => (hpush t).2.1) cv small hlim δ hd] with e he t ht
    have v := he t ht
    unfold V at v
    rw [((hpush t).2.2.2 _ (hb t)).2.1,Real.norm_eq_abs,smul_eq_mul,inv_mul_eq_div] at v
    simp only [pushedMag,X,Y,D,add_zero,add_sub_cancel] at v
    exact v

/-- A perturbation vanishing to positive order, transverse at leading order,
forces the angular equation without a direct scalar variation of that order.
The comparison flow will require harmonicity and the prescribed jets of q.
The direct estimate itself only needs the field limit. -/
theorem direct_of_field {p q : Poly} (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (_ih : IsHarmonic q) (_iq : Seed.Fits q) (x y : ℝ) {j : ℕ} (hj : 0 < j)
    {B : ℝ → Euclid3} (cb : ContinuousOn B (Icc (-π) π)) (hb : ∀ t, angular t (B t) = 0)
    (lim : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖(e^j)⁻¹ • (field q (t,g.ray x y e t) - field p (t,g.ray x y e t)) - B t‖ < δ) :
    Direct g q x y j (fun t => (radial t (B t)/(2-cos t), B t 2/(2-cos t))) := by
  obtain ⟨a,b,c⟩ := g.field_inputs (q := q) hh hp x y hj cb hb lim
  exact ⟨a,b,c⟩

end PlasmaLean.Circular.Construction.Flow
