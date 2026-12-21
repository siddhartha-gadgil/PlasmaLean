/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SecondOrbit

/-! # Second-order expansion of a trajectory with varying launch direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter Real
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem compact_shift {A : Type*} [NormedAddCommGroup A]
    {g : A → F} {S : Set A} (compact : IsCompact S) (cg : ∀ z ∈ S, ContinuousAt g z)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x ∈ Metric.ball z δ, ‖g x - g z‖ < η := by
  let U := {p : A × A | ‖g (p.1 + p.2) - g p.1‖ < η}
  have hs : S ×ˢ {(0:A)} ⊆ interior U := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change x = 0 at hx
    subst x
    have c : ContinuousAt g (z+0) := by simpa using cg z hz
    have c1 : ContinuousAt (fun p : A × A => g (p.1 + p.2)) (z,0) :=
      c.comp (f := fun p : A × A => p.1+p.2) (x := (z,0)) (by fun_prop)
    have c2 : ContinuousAt (fun p : A × A => g p.1) (z,0) :=
      (cg z hz).comp (f := Prod.fst) (x := (z,(0:A))) continuous_fst.continuousAt
    exact mem_interior_iff_mem_nhds.mpr
      ((c1.sub c2).norm.eventually (gt_mem_nhds (by simpa using hη)))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz x hx
  have hh : x-z ∈ Metric.ball (0:A) δ := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have he := interior_subset (h3 (show (z,x-z) ∈ u ×ˢ v from ⟨h1 hz,hd hh⟩))
  simpa [U] using he

/-- Local C² Taylor expansion along the varying scaled directions. -/
theorem varying_ray_second {f : E → F} {S : Set ℝ} {c R₀ : ℝ → E} {R : ℝ → ℝ → E} (compact : IsCompact S)
    (cc : ContinuousOn c S) (cr₀ : ContinuousOn R₀ S)
    (conv : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S, ‖R e t - R₀ t‖ < δ)
    (smooth : ∀ t ∈ S, ContDiffAt ℝ 2 f (c t)) (zero : ∀ t ∈ S, f (c t) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖(e^2)⁻¹ • (f (c t + e • R e t) - fderiv ℝ f (c t) (e • R e t)) -
        (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) (c t) (R₀ t) (R₀ t)‖ < η := by
  let H := fderiv ℝ (fderiv ℝ f)
  let Q := fun p : E × E => (1/2:ℝ) • H p.1 p.2 p.2
  have cq : ∀ z ∈ (fun t => (c t,R₀ t)) '' S, ContinuousAt Q z := by
    rintro _ ⟨t,ht,rfl⟩
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (c t) := (smooth t ht).fderiv_right (by norm_num)
    have ch : ContinuousAt H (c t) := h1.continuousAt_fderiv one_ne_zero
    have hh : ContinuousAt (fun p : E × E => H p.1) (c t,R₀ t) :=
      ch.comp (x := (c t,R₀ t)) (f := Prod.fst) continuous_fst.continuousAt
    exact continuousAt_const.smul
      ((hh.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt)
  obtain ⟨ρ,hρ,hq⟩ := compact_shift (compact.image_of_continuousOn (cc.prodMk cr₀)) cq
    (show 0 < η/2 by positivity)
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cr₀
  let C := |M|+1
  have hc : 0 < C := by unfold C; positivity
  let d := η / 2 / C^2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,hb⟩ := local_bound (f := f) (compact.image_of_continuousOn cc)
    (by rintro _ ⟨t,ht,rfl⟩; exact smooth t ht)
    (by rintro _ ⟨t,ht,rfl⟩; exact zero t ht) hd
  have ev : ∀ᶠ e : ℝ in 𝓝 0, ‖e‖ * C < δ :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin,conv (min ρ 1) (lt_min hρ one_pos),
    ev.filter_mono nhdsWithin_le_nhds] with e he hl he' t ht
  have hn : e ≠ 0 := he
  obtain ⟨hρ',haux⟩ := lt_min_iff.mp (hl t ht)
  have hm : ‖R e t‖ ≤ C := by
    unfold C
    linarith [le_abs_self M,hM t ht,norm_le_norm_sub_add (R e t) (R₀ t)]
  have hq' : ‖Q (c t,R e t) - Q (c t,R₀ t)‖ < η/2 := by
    apply hq (c t,R₀ t) ⟨t,ht,rfl⟩
    simpa [Metric.mem_ball,Prod.dist_eq,dist_eq_norm] using hρ'
  have hx : ‖e • R e t‖ < δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_lt he'
  have ha := hb _ ⟨t,ht,rfl⟩ _ hx
  let D := fderiv ℝ (fderiv ℝ f) (c t)
  have hs : (1/2:ℝ) • D (R e t) (R e t) = (e^2)⁻¹ • ((1/2:ℝ) • D (e • R e t) (e • R e t)) := by
    simp only [map_smul,smul_apply,smul_smul]
    congr 1
    field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q (c t,R e t)) _).trans_lt
    (lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ hq') (add_halves η))
  change ‖_ - (1/2:ℝ) • D (R e t) (R e t)‖ ≤ η/2
  rw [hs,← smul_sub,norm_smul]
  refine le_trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) ?_
  rw [norm_inv,norm_pow,norm_smul]
  calc
    _ = d * ‖R e t‖^2 := by field_simp
    _ ≤ d * C^2 := by gcongr
    _ = η / 2 := div_mul_cancel₀ _ (by positivity)

/-- A launch with a uniformly converging family of linearized trajectories has a uniform quadratic correction determined by the
Hessian of the field along the zero orbit. -/
theorem varying_orbit {f : ℝ → E → E} {X R : ℝ → ℝ → E} {R₀ W : ℝ → E} {K r : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (smooth : ∀ t ∈ Icc (-π) π, ContDiffAt ℝ 2 (Function.uncurry f) (t,0))
    (zero : ∀ t, f t 0 = 0)
    (lip : ∀ t ∈ Icc (-π) π, ∀ u ∈ Metric.closedBall (0:E) r,
      ∀ v ∈ Metric.closedBall (0:E) r, ‖f t u - f t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), X e 0 = e • R e 0 ∧ ∀ t ∈ Icc (-π) π,
      HasDerivAt (X e) (f t (X e t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, ‖X e t‖ < δ)
    (cr₀ : ContinuousOn R₀ (Icc (-π) π))
    (conv : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, ‖R e t - R₀ t‖ < δ)
    (dr : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      HasDerivAt (R e) (fderiv ℝ (Function.uncurry f) (t,0) (0,R e t)) t)
    (h0 : W 0 = 0)
    (dw : ∀ t ∈ Icc (-π) π, HasDerivAt W
      (fderiv ℝ (Function.uncurry f) (t,0) (0,W t) +
        (1/2:ℝ) • fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t,0) (0,R₀ t) (0,R₀ t)) t)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖(e^2)⁻¹ • (X e t - e • R e t) - W t‖ < η := by
  let A := Function.uncurry f
  let Y := fun (e t : ℝ) => e • R e t
  let g := fun t (u : E) => fderiv ℝ A (t,0) (0,u)
  let P := fun t => (1/2:ℝ) • fderiv ℝ (fderiv ℝ A) (t,0) (0,R₀ t) (0,R₀ t)
  have dY (e : ℝ) (de : ∀ t ∈ Icc (-π) π,
      HasDerivAt (R e) (fderiv ℝ A (t,0) (0,R e t)) t) (t : ℝ) (ht : t ∈ Icc (-π) π) : HasDerivAt (Y e) (g t (Y e t)) t := by
    have he : g t (Y e t) = e • (fderiv ℝ A (t,0) (0,R e t)) := by
      rw [← map_smul]
      simp [g,Y]
    rw [he]
    exact (de t ht).const_smul e
  refine forced_difference (f:=f) (g:=g) (X:=X) (Y:=Y) (V:=W) (P:=P) 2 (by norm_num) hr hK
    (fun t ht => (smooth t ht).of_le (by norm_num)) lip ?_ ?_ h0 dw ?_ η hη
  · filter_upwards [hs,dr] with e he de
    exact ⟨he.1,fun t ht => ⟨he.2 t ht,dY e de t ht⟩⟩
  · intro δ hδ
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cr₀
    have ev : ∀ᶠ e : ℝ in 𝓝 0, ‖e‖ * (M+1) < δ :=
      (continuous_id.norm.mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ))
    filter_upwards [small δ hδ,conv 1 one_pos,ev.filter_mono nhdsWithin_le_nhds] with e he hl hb t ht
    refine ⟨he t ht,?_⟩
    unfold Y
    rw [norm_smul]
    have hm : ‖R e t‖ ≤ M+1 := by
      linarith [hM t ht,hl t ht,norm_le_norm_sub_add (R e t) (R₀ t)]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_lt hb
  · intro δ hδ
    have cv : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
        ‖((0:ℝ),R e t) - ((0:ℝ),R₀ t)‖ < ρ := by
      intro ρ hρ
      filter_upwards [conv ρ hρ] with e he t ht
      simpa [Prod.norm_def,hρ] using he t ht
    have hh := varying_ray_second (f:=A) (c:=fun t : ℝ => (t,(0:E)))
      (R:=fun e t => ((0:ℝ),R e t)) (R₀:=fun t => ((0:ℝ),R₀ t))
      isCompact_Icc (continuousOn_id.prodMk continuousOn_const) (continuousOn_const.prodMk cr₀) cv
      smooth (fun t _ => zero t) δ hδ
    filter_upwards [hh] with e he t ht
    simpa [A,g,Y,P,Function.uncurry] using he t ht

end PlasmaLean.Circular.SecondFlow
