/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring

/-! # Uniform second variation along compact families of critical points -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


omit [NormedSpace ℝ F] in
private theorem compact_shift {A : Type*} [NormedAddCommGroup A]
    {g : A → F} (cg : Continuous g) {S : Set A} (compact : IsCompact S)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x ∈ Metric.ball z δ, ‖g x - g z‖ ≤ η := by
  let U := {p : A × A | ‖g (p.1 + p.2) - g p.1‖ < η}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hs : S ×ˢ {(0:A)} ⊆ U := by
    rintro ⟨z,x⟩ ⟨_,hx⟩
    change x = 0 at hx
    subst x
    simpa [U] using hη
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton hu hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz x hx
  have hh : x-z ∈ Metric.ball (0:A) δ := by simpa [Metric.mem_ball,dist_eq_norm] using hx
  have he := h3 (show (z,x-z) ∈ u ×ˢ v from ⟨h1 hz,hd hh⟩)
  simp only [U,mem_ofPred_eq,add_sub_cancel] at he
  exact he.le

private theorem taylor {f : E → F} {z x : E} {d δ : ℝ}
    (smooth : ContDiff ℝ 2 f) (hf : f z = 0) (hd : fderiv ℝ f z = 0)
    (h : ∀ y ∈ Metric.ball z δ,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ d)
    (hd0 : 0 ≤ d) (hx : ‖x‖ < δ) :
    ‖f (z+x) - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) z x x‖ ≤ d * ‖x‖^2 := by
  let D := fderiv ℝ (fderiv ℝ f) z
  let path := fun t : ℝ => z+t • x
  let rem := fun t : ℝ => f (path t) - ((1/2:ℝ)*t*t) • D x x
  let dr := fun t => fderiv ℝ f (path t) x - t • D x x
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := smooth.fderiv_right (by norm_num)
  have der (t : ℝ) : HasDerivAt rem (dr t) t := by
    have dp : HasDerivAt path x t := by
      simpa [path] using ((hasDerivAt_id' t).smul_const x).const_add z
    have ds : HasDerivAt (fun y : ℝ => (1/2:ℝ)*y*y) t t := by
      convert ((hasDerivAt_id' t).const_mul (1/2:ℝ)).mul (hasDerivAt_id' t) using 1
      ring
    exact (((smooth.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t dp).sub
      (ds.smul_const _)
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖dr t‖ ≤ d * ‖x‖^2 := by
    have htx : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hp : path t ∈ Metric.ball z δ := by
      simpa [path,Metric.mem_ball,dist_eq_norm] using htx.trans_lt hx
    have he := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => h1.differentiable one_ne_zero y) h
      (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg _) hx)) hp
    have hh : ‖fderiv ℝ f (path t) - t • D x‖ ≤ d * ‖x‖ := by
      simpa [D,path,hd] using he.trans (mul_le_mul_of_nonneg_left
        (show ‖path t - z‖ ≤ ‖x‖ by simpa [path] using htx) hd0)
    rw [sq,← mul_assoc]
    exact ((fderiv ℝ f (path t) - t • D x).le_of_opNorm_le hh x)
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (der t).hasDerivWithinAt) bound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa [rem,D,path,hf] using ht

/-- Uniform second-order limit of a C² observable on an entire compact
family of critical zeros, requiring only first-order convergence of
the perturbations. -/
theorem quadratic_limit {f : E → F} {c : ℝ → E} {S : Set ℝ}
    {X : ℝ → ℝ → E} {V : ℝ → E} (smooth : ContDiff ℝ 2 f)
    (cc : Continuous c) (compact : IsCompact S)
    (hf : ∀ t ∈ S, f (c t) = 0) (hd : ∀ t ∈ S, fderiv ℝ f (c t) = 0)
    (cv : ContinuousOn V S)
    (limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ),
      ∀ t ∈ S, ‖e⁻¹ • X e t - V t‖ < δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖(e^2)⁻¹ • f (c t + X e t) - (1/2:ℝ) • fderiv ℝ (fderiv ℝ f) (c t) (V t) (V t)‖ < η := by
  let H := fderiv ℝ (fderiv ℝ f)
  let Q := fun p : E × E => (1/2:ℝ) • H p.1 p.2 p.2
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := smooth.fderiv_right (by norm_num)
  have ch : Continuous H := h1.continuous_fderiv one_ne_zero
  have cq : Continuous Q := continuous_const.smul
    (((ch.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cv
  let C := |M|+1
  have hC : 0 < C := by unfold C; positivity
  let d := η / 3 / C^2
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,ht⟩ := compact_shift (F := E →L[ℝ] E →L[ℝ] F) (g := H) ch (compact.image cc) hp
  obtain ⟨ρ,hρ,hq⟩ := compact_shift cq
    (compact.image_of_continuousOn (cc.continuousOn.prodMk cv))
    (show 0 < η/3 by positivity)
  have ev : ∀ᶠ e : ℝ in 𝓝 0, ‖e‖ * C < δ :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [self_mem_nhdsWithin, limit (min ρ 1) (lt_min hρ one_pos),
    ev.filter_mono nhdsWithin_le_nhds] with e he hl he' t hst
  have hn : e ≠ 0 := he
  let y := e⁻¹ • X e t
  obtain ⟨hρ',haux⟩ := lt_min_iff.mp (hl t hst)
  have hy : ‖y‖ ≤ C := by
    unfold C y
    linarith [norm_le_norm_sub_add (e⁻¹ • X e t) (V t), hM t hst, le_abs_self M]
  have eq : e • y = X e t := smul_inv_smul₀ hn _
  have hx : ‖X e t‖ < δ := by
    rw [← eq,norm_smul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_lt he'
  have ha := taylor smooth (hf t hst) (hd t hst) (ht _ ⟨t,hst,rfl⟩) hp.le hx
  have hb : ‖Q (c t,y) - Q (c t,V t)‖ ≤ η/3 := by
    apply hq (c t,V t) ⟨t,hst,rfl⟩
    simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm,y] using hρ'
  have hs : Q (c t,y) = (e^2)⁻¹ • ((1/2:ℝ) • H (c t) (X e t) (X e t)) := by
    simp only [Q, y, map_smul, smul_apply, smul_smul]
    congr 1
    ring
  have hc : ‖(e^2)⁻¹ • f (c t + X e t) - Q (c t,y)‖ ≤ η/3 := by
    rw [hs,← smul_sub,norm_smul]
    refine (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_
    rw [norm_inv,norm_pow,← eq,norm_smul]
    calc
      _ = d * ‖y‖^2 := by field_simp
      _ ≤ d * C^2 := by gcongr
      _ = η / 3 := div_mul_cancel₀ _ (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q (c t,y)) _).trans_lt
    ((add_le_add hc hb).trans_lt (by linarith))

end PlasmaLean.Circular.FlowVariation
