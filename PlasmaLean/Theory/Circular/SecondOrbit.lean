/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.ForcedDifference
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Second-order expansion of a single trajectory at the zero solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter Real
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem taylor {f : E → F} {z x : E} {d δ : ℝ}
    (smooth : ∀ y ∈ Metric.ball z δ, ContDiffAt ℝ 2 f y)
    (h : ∀ y ∈ Metric.ball z δ,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ d)
    (hd0 : 0 ≤ d) (hx : ‖x‖ < δ) :
    ‖f (z+x) - f z - fderiv ℝ f z x - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) z x x‖ ≤ d * ‖x‖^2 := by
  let D := fderiv ℝ (fderiv ℝ f) z
  let path := fun t : ℝ => z+t • x
  let rem := fun t : ℝ => f (path t) - t • fderiv ℝ f z x - ((1/2:ℝ)*t*t) • D x x
  let dr := fun t => fderiv ℝ f (path t) x - fderiv ℝ f z x - t • D x x
  have h1 (y) (hy : y ∈ Metric.ball z δ) : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
    (smooth y hy).fderiv_right (by norm_num)
  have der (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt rem (dr t) t := by
    have dp : HasDerivAt path x t := by
      simpa [path] using ((hasDerivAt_id' t).smul_const x).const_add z
    have ds : HasDerivAt (fun y : ℝ => (1/2:ℝ)*y*y) t t := by
      convert ((hasDerivAt_id' t).const_mul (1/2:ℝ)).mul (hasDerivAt_id' t) using 1
      ring
    have hp : path t ∈ Metric.ball z δ := by
      have htx : ‖t • x‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      simpa [path,Metric.mem_ball,dist_eq_norm] using htx.trans_lt hx
    have dt := (hasDerivAt_id' t).smul_const (fderiv ℝ f z x)
    rw [one_smul] at dt
    exact ((((smooth _ hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t dp).sub dt).sub
      (ds.smul_const _)
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖dr t‖ ≤ d * ‖x‖^2 := by
    have htx : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hp : path t ∈ Metric.ball z δ := by
      simpa [path,Metric.mem_ball,dist_eq_norm] using htx.trans_lt hx
    have he := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => (h1 y hy).differentiableAt one_ne_zero) h
      (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg _) hx)) hp
    have hh : ‖fderiv ℝ f (path t) - fderiv ℝ f z - t • D x‖ ≤ d * ‖x‖ := by
      simpa [D,path] using he.trans (mul_le_mul_of_nonneg_left
        (show ‖path t - z‖ ≤ ‖x‖ by simpa [path] using htx) hd0)
    rw [sq,← mul_assoc]
    exact ((fderiv ℝ f (path t) - fderiv ℝ f z - t • D x).le_of_opNorm_le hh x)
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (der t h).hasDerivWithinAt) bound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa [rem,D,path,sub_add_eq_sub_sub,sub_sub,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using ht

omit [NormedSpace ℝ E] in
private theorem near {G : Type*} [NormedAddCommGroup G]
    {a b : E × E → G} {p : E × E} {η : ℝ}
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) (he : a p = b p) (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, ‖a q - b q‖ ≤ η :=
  (ha.sub hb).norm.eventually (ge_mem_nhds (by simpa [he] using hη))

theorem local_bound_general {f : E → F} {S : Set E} (compact : IsCompact S)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 2 f z)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x : E, ‖x‖ < δ →
      ‖f (z+x) - f z - fderiv ℝ f z x - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) z x x‖ ≤ η * ‖x‖^2 := by
  let D := fderiv ℝ (fderiv ℝ f)
  let U := {p : E × E | ContDiffAt ℝ 2 f (p.1+p.2) ∧ ‖D (p.1+p.2) - D p.1‖ ≤ η}
  have hu : S ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt (fun p : E × E => p.1 + p.2) (z,0) := by fun_prop
    have h0 : ContDiffAt ℝ 2 f (z+0) := by simpa using smooth z hz
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (z+0) := h0.fderiv_right (by norm_num)
    have cd : ContinuousAt D (z+0) := h1.continuousAt_fderiv one_ne_zero
    have cd' : ContinuousAt D z := by simpa using cd
    have c1 : ContinuousAt (fun p : E × E => D (p.1 + p.2)) (z,0) :=
      cd.comp (f := fun p : E × E => p.1 + p.2) (x := (z,0)) c
    have c2 : ContinuousAt (fun p : E × E => D p.1) (z,0) :=
      cd'.comp (f := Prod.fst) (x := (z,(0:E))) continuous_fst.continuousAt
    have ev := near (a := fun p : E × E => D (p.1+p.2)) (b := fun p => D p.1)
      (p := (z,0)) c1 c2 (by simp) hη
    change ∀ᶠ p in 𝓝 (z,(0:E)), p ∈ U
    filter_upwards [c.tendsto.eventually (h0.eventually (by simp)),ev] with p hp hp1
    exact ⟨hp,hp1⟩
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hu
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz x hx
  have hp (y) (hy : y ∈ Metric.ball z δ) :
      ContDiffAt ℝ 2 f y ∧ ‖D y - D z‖ ≤ η := by
    have hh : y-z ∈ Metric.ball (0:E) δ := by simpa [Metric.mem_ball,dist_eq_norm] using hy
    have hm := interior_subset (h3 (show (z,y-z) ∈ u ×ˢ v from ⟨h1 hz,hd hh⟩))
    simpa [U] using hm
  exact taylor (fun y hy => (hp y hy).1) (fun y hy => (hp y hy).2) hη.le hx

theorem local_bound {f : E → F} {S : Set E} (compact : IsCompact S)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (zero : ∀ z ∈ S, f z = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x : E, ‖x‖ < δ →
      ‖f (z+x) - fderiv ℝ f z x - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) z x x‖ ≤ η * ‖x‖^2 := by
  obtain ⟨δ,hδ,h⟩ := local_bound_general compact smooth hη
  refine ⟨δ,hδ,fun z hz x hx => ?_⟩
  simpa only [zero z hz,sub_zero] using h z hz x hx

/-- Local C² Taylor expansion along the scaled linear trajectory. -/
theorem ray_second {f : E → F} {S : Set ℝ} {c R : ℝ → E} (compact : IsCompact S)
    (cc : ContinuousOn c S) (cr : ContinuousOn R S)
    (smooth : ∀ t ∈ S, ContDiffAt ℝ 2 f (c t)) (zero : ∀ t ∈ S, f (c t) = 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖(e^2)⁻¹ • (f (c t + e • R t) - fderiv ℝ f (c t) (e • R t)) -
        (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) (c t) (R t) (R t)‖ < η := by
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cr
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
  filter_upwards [self_mem_nhdsWithin,ev.filter_mono nhdsWithin_le_nhds] with e he he' t ht
  have hn : e ≠ 0 := he
  have hm : ‖R t‖ ≤ C := by unfold C; linarith [le_abs_self M,hM t ht]
  have hx : ‖e • R t‖ < δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_lt he'
  have ha := hb _ ⟨t,ht,rfl⟩ _ hx
  let D := fderiv ℝ (fderiv ℝ f) (c t)
  have hs : (1/2:ℝ) • D (R t) (R t) = (e^2)⁻¹ • ((1/2:ℝ) • D (e • R t) (e • R t)) := by
    simp only [map_smul,smul_apply,smul_smul]
    congr 1
    field_simp
  rw [hs,← smul_sub,norm_smul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) ?_
  rw [norm_inv,norm_pow,norm_smul]
  calc
    _ = d * ‖R t‖^2 := by field_simp
    _ ≤ d * C^2 := by gcongr
    _ = η / 2 := div_mul_cancel₀ _ (by positivity)
    _ < η := half_lt_self hη


/-- A linear launch has a uniform quadratic correction determined by the
Hessian of the field along the zero orbit. -/
theorem second_orbit {f : ℝ → E → E} {X : ℝ → ℝ → E} {R W : ℝ → E} {K r : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (smooth : ∀ t ∈ Icc (-π) π, ContDiffAt ℝ 2 (Function.uncurry f) (t,0))
    (zero : ∀ t, f t 0 = 0)
    (lip : ∀ t ∈ Icc (-π) π, ∀ u ∈ Metric.closedBall (0:E) r,
      ∀ v ∈ Metric.closedBall (0:E) r, ‖f t u - f t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), X e 0 = e • R 0 ∧ ∀ t ∈ Icc (-π) π,
      HasDerivAt (X e) (f t (X e t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π, ‖X e t‖ < δ)
    (dr : ∀ t ∈ Icc (-π) π,
      HasDerivAt R (fderiv ℝ (Function.uncurry f) (t,0) (0,R t)) t)
    (h0 : W 0 = 0)
    (dw : ∀ t ∈ Icc (-π) π, HasDerivAt W
      (fderiv ℝ (Function.uncurry f) (t,0) (0,W t) +
        (1/2:ℝ) • fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t,0) (0,R t) (0,R t)) t)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      ‖(e^2)⁻¹ • (X e t - e • R t) - W t‖ < η := by
  let A := Function.uncurry f
  let Y := fun (e t : ℝ) => e • R t
  let g := fun t (u : E) => fderiv ℝ A (t,0) (0,u)
  let P := fun t => (1/2:ℝ) • fderiv ℝ (fderiv ℝ A) (t,0) (0,R t) (0,R t)
  have cr : ContinuousOn R (Icc (-π) π) := fun t ht => (dr t ht).continuousAt.continuousWithinAt
  have dY (e t : ℝ) (ht : t ∈ Icc (-π) π) : HasDerivAt (Y e) (g t (Y e t)) t := by
    have he : g t (Y e t) = e • (fderiv ℝ A (t,0) (0,R t)) := by
      rw [← map_smul]
      simp [g,Y]
    rw [he]
    exact (dr t ht).const_smul e
  refine forced_difference (f:=f) (g:=g) (X:=X) (Y:=Y) (V:=W) (P:=P) 2 (by norm_num) hr hK
    (fun t ht => (smooth t ht).of_le (by norm_num)) lip ?_ ?_ h0 dw ?_ η hη
  · filter_upwards [hs] with e he
    exact ⟨he.1,fun t ht => ⟨he.2 t ht,dY e t ht⟩⟩
  · intro δ hδ
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cr
    have ev : ∀ᶠ e : ℝ in 𝓝 0, ‖e‖ * M < δ :=
      (continuous_id.norm.mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ))
    filter_upwards [small δ hδ,ev.filter_mono nhdsWithin_le_nhds] with e he hb t ht
    refine ⟨he t ht,?_⟩
    unfold Y
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_lt hb
  · intro δ hδ
    have hh := ray_second (f:=A) (c:=fun t : ℝ => (t,(0:E))) (R:=fun t => ((0:ℝ),R t))
      isCompact_Icc (continuousOn_id.prodMk continuousOn_const) (continuousOn_const.prodMk cr)
      smooth (fun t _ => zero t) δ hδ
    filter_upwards [hh] with e he t ht
    simpa [A,g,Y,P,Function.uncurry] using he t ht

end PlasmaLean.Circular.SecondFlow
