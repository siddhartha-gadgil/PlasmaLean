/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith

/-! # Uniform transfer of a first differing jet through a smooth observable -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem tube_error {f : ℝ × E → F} {S : Set ℝ} (compact : IsCompact S)
    (smooth : ∀ t ∈ S, ContDiffAt ℝ 1 f (t,0)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ x y : E, ‖x‖ < δ → ‖y‖ < δ →
      ‖f (t,x) - f (t,y) - fderiv ℝ f (t,0) (0,x-y)‖ ≤ η * ‖x-y‖ := by
  let A := fderiv ℝ f
  let U := {z : ℝ × E | DifferentiableAt ℝ f z ∧ ‖A z - A (z.1,0)‖ ≤ η}
  have hs : S ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨t,e⟩ ⟨ht,he⟩
    change e = 0 at he
    subst e
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt A (t,0) := (smooth t ht).continuousAt_fderiv one_ne_zero
    have d : ContinuousAt (fun z : ℝ × E => A (z.1,0)) (t,0) :=
      c.comp (x := (t,0)) (f := fun z : ℝ × E => (z.1,(0:E))) (by fun_prop)
    have h := (c.sub d).norm.eventually (gt_mem_nhds
      (show ‖A (t,0) - A (t,0)‖ < η by simpa using hη))
    change ∀ᶠ z in 𝓝 (t,(0:E)), z ∈ U
    filter_upwards [(smooth t ht).eventually (by simp), h] with z hz hz'
    exact ⟨hz.differentiableAt one_ne_zero, le_of_lt hz'⟩
  obtain ⟨u,v,_,hv,hu,h0,he⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro t ht x y hx hy
  let W := {t} ×ˢ Metric.ball (0:E) δ
  have reg : ∀ z ∈ W, DifferentiableAt ℝ f z ∧ ‖A z - A (t,0)‖ ≤ η := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z = t at hz
    subst z
    exact interior_subset (he (show (t,w) ∈ u ×ˢ v from ⟨hu ht,hd hw⟩))
  have cv : Convex ℝ W := (convex_singleton t).prod (convex_ball (0:E) δ)
  have h := cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (reg z hz).1) (fun z hz => (reg z hz).2)
    (show (t,y) ∈ W from ⟨rfl,by simpa using hy⟩) (show (t,x) ∈ W from ⟨rfl,by simpa using hx⟩)
  simpa [A,Prod.mk_sub_mk] using h


/-- If two families approach the same zero section and their rescaled
difference converges uniformly, a smooth observable sends the limit to
its state derivative applied to that difference. The order j may be odd. -/
theorem moving_derivative {f : ℝ × E → F} {X Y : ℝ → ℝ → E} {V : ℝ → E} {S : Set ℝ}
    (j : ℕ) (compact : IsCompact S) (smooth : ∀ t ∈ S, ContDiffAt ℝ 1 f (t,0))
    (cv : ContinuousOn V S)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖X e t‖ < δ ∧ ‖Y e t‖ < δ)
    (limit : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖(e^j)⁻¹ • (X e t - Y e t) - V t‖ < δ)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      ‖(e^j)⁻¹ • (f (t,X e t) - f (t,Y e t)) - fderiv ℝ f (t,0) (0,V t)‖ < η := by
  let A := fun t => fderiv ℝ f (t,0)
  have ca : ContinuousOn A S := by
    intro t ht
    exact (((smooth t ht).continuousAt_fderiv one_ne_zero).comp (x := t)
      (f := fun u => (u,(0:E))) (by fun_prop)).continuousWithinAt
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cv
  obtain ⟨N,hN⟩ := compact.exists_bound_of_continuousOn ca
  let d := η / (|M|+|N|+2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,htube⟩ := tube_error compact smooth hd
  filter_upwards [small δ hδ, limit (min d 1) (lt_min hd one_pos)] with e he hl
  intro t ht
  let c := (e^j)⁻¹
  let z := c • (X e t - Y e t)
  have hz : ‖z - V t‖ < min d 1 := hl t ht
  obtain ⟨hzd,hz1⟩ := lt_min_iff.mp hz
  have hs : ‖z‖ ≤ |M|+1 := by
    linarith [norm_le_norm_sub_add z (V t), hM t ht, le_abs_self M]
  have h1 : ‖c • (f (t,X e t) - f (t,Y e t)) - A t (0,z)‖ ≤ d * (|M|+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hd.le)
    have H : (c • ((0:ℝ), X e t - Y e t)) = ((0:ℝ),z) := by
      ext <;> simp [z]
    rw [← H, map_smul, ← smul_sub, norm_smul]
    unfold z
    rw [norm_smul, mul_left_comm d]
    exact mul_le_mul_of_nonneg_left (htube t ht _ _ (he t ht).1 (he t ht).2) (norm_nonneg _)
  have h2 : ‖A t (0,z) - A t (0,V t)‖ ≤ |N| * d := by
    rw [← map_sub, Prod.mk_sub_mk, sub_self]
    have bound := (A t).le_of_opNorm_le ((hN t ht).trans (le_abs_self _)) (0,z-V t)
    simpa using bound.trans (mul_le_mul_of_nonneg_left
      (show ‖((0:ℝ),z-V t)‖ ≤ d by simpa using hzd.le) (abs_nonneg _))
  have eq : d * (|M|+|N|+2) = η := div_mul_cancel₀ η (by positivity)
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (A t (0,z)) _) ?_
  exact lt_of_le_of_lt (add_le_add h1 h2) (by linarith)

end PlasmaLean.Circular.FlowVariation
