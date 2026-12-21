/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Uniform first-order consistency on a compact family of launch rays -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tube {S : Set ℝ} (compact : IsCompact S) (P : ℝ × ℝ → Prop)
    (h : ∀ t ∈ S, ∀ᶠ z in 𝓝 (t, (0:ℝ)), P z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ e ∈ Metric.ball (0:ℝ) δ, P (t,e) := by
  have hs : S ×ˢ {(0:ℝ)} ⊆ interior {z | P z} := by
    rintro ⟨t,e⟩ ⟨ht,he⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨u,v,_,hv,hu,h0,he⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 (mem_singleton _)))
  exact ⟨δ,hδ,fun t ht e he' => interior_subset (he ⟨hu ht, hd he'⟩)⟩

/-- Compactness of the time interval allows one launch threshold to
work simultaneously along the entire reference solution. -/
theorem small_ray {R : ℝ → E} {S : Set ℝ} (compact : IsCompact S) (cr : Continuous R)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ S, ε • R t ∈ Metric.closedBall (0:E) r := by
  have c : Continuous (fun z : ℝ × ℝ => z.2 • R z.1) := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := tube compact (fun z => z.2 • R z.1 ∈ Metric.closedBall (0:E) r)
    (fun t _ => (c.continuousAt (x := (t,(0:ℝ)))).eventually
      (eventually_mem_set.mpr (by simpa using Metric.closedBall_mem_nhds (0:E) hr)))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with e he t ht
  exact hd t ht e he

private theorem along {F : ℝ → E → E} {t e : ℝ} {y : E}
    (hd : DifferentiableAt ℝ (Function.uncurry F) (t,e • y)) :
    HasDerivAt (fun u : ℝ => F t (u • y))
      (fderiv ℝ (Function.uncurry F) (t,e • y) (0,y)) e := by
  have h : HasDerivAt (fun u : ℝ => (t,u • y)) ((0:ℝ),y) e := by
    simpa using ((hasDerivAt_const e t).hasFDerivAt.prodMk
      ((hasDerivAt_id' e).smul_const y).hasFDerivAt).hasDerivAt
  exact hd.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (t,u • y)) e h

/-- The linearized right-hand side has uniformly little-oh residual
on a compact time set. Smoothness is needed only at the zero section. -/
theorem uniform_defect {F : ℝ → E → E} {R : ℝ → E} {S : Set ℝ} (compact : IsCompact S)
    (smooth : ∀ t ∈ S, ContDiffAt ℝ 1 (Function.uncurry F) (t,0))
    (zero : ∀ t, F t 0 = 0) (cr : Continuous R) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ S,
      ‖F t (ε • R t) - ε • deriv (fun e : ℝ => F t (e • R t)) 0‖ ≤ η * ‖ε‖ := by
  let pt := fun z : ℝ × ℝ => (z.1, z.2 • R z.1)
  let D := fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry F) (pt z) (0, R z.1)
  have cp : Continuous pt := by unfold pt; fun_prop
  have h : ∀ t ∈ S, ∀ᶠ z in 𝓝 (t,(0:ℝ)), DifferentiableAt ℝ (Function.uncurry F) (pt z) ∧
      ‖D z - D (z.1,0)‖ ≤ η := by
    intro t ht
    have cs : ContDiffAt ℝ 1 (Function.uncurry F) (pt (t,0)) := by simpa [pt] using smooth t ht
    have cd : ContinuousAt D (t,0) := by
      exact ((cs.continuousAt_fderiv one_ne_zero).comp cp.continuousAt).clm_apply (by fun_prop)
    have c0 : ContinuousAt (fun z : ℝ × ℝ => D (z.1,0)) (t,0) :=
      cd.comp (x := (t,0)) (f := fun z : ℝ × ℝ => (z.1,(0:ℝ))) (by fun_prop)
    have he := (cd.sub c0).norm.eventually (gt_mem_nhds (show ‖D (t,0) - D (t,0)‖ < η by
      simpa using hη))
    filter_upwards [cp.continuousAt.tendsto.eventually (cs.eventually (by simp)), he] with z hz hz'
    exact ⟨hz.differentiableAt one_ne_zero, le_of_lt hz'⟩
  obtain ⟨δ,hδ,hd⟩ := tube compact _ h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with ε hε t ht
  have hzero : (0:ℝ) ∈ Metric.ball (0:ℝ) δ := Metric.mem_ball_self hδ
  have key (e : ℝ) (he : e ∈ Metric.ball (0:ℝ) δ) :
      HasDerivAt (fun u : ℝ => F t (u • R t)) (D (t,e)) e :=
    along (F := F) (t := t) (y := R t) (hd t ht e he).1
  have hder (e : ℝ) (he : e ∈ Metric.ball (0:ℝ) δ) :
      HasDerivAt (fun u : ℝ => F t (u • R t) - u • D (t,0)) (D (t,e) - D (t,0)) e := by
    simpa using (key e he).fun_sub ((hasDerivAt_id' e).smul_const (D (t,0)))
  have he := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun e => D (t,e) - D (t,0)) (fun e h' => (hder e h').hasDerivWithinAt)
    (C := η) (fun e h' => (hd t ht e h').2) hzero hε
  rw [(key 0 hzero).deriv]
  simpa [zero] using he

end PlasmaLean.Circular.FlowVariation
