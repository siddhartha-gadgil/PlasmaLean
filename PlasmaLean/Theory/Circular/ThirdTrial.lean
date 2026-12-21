/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.ThirdTaylor

/-! # Velocity residual of the cubic trial trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.SecondFlow
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem tube {S : Set ℝ} (compact : IsCompact S) (P : ℝ → ℝ → Prop)
    (h : ∀ t ∈ S, ∀ᶠ p in 𝓝 (t,(0:ℝ)), P p.1 p.2) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S, P t e := by
  let U := {p : ℝ × ℝ | P p.1 p.2}
  have hu : S ×ˢ {(0:ℝ)} ⊆ interior U := by
    rintro ⟨t,e⟩ ⟨ht,he⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (h2 (mem_singleton _)))] with e he t ht
  exact interior_subset (h3 (show (t,e) ∈ u ×ˢ v from ⟨h1 ht,he⟩))

private theorem trial_identity (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F)
    (C : E →L[ℝ] E →L[ℝ] E →L[ℝ] F) (d w v : E) (a : F) {e : ℝ} (he : e ≠ 0) :
    let u := w + e • v
    let y := d + e • u
    let x := e • y
    (e^3)⁻¹ • (a - e • A d - e^2 • (A w + (1/2:ℝ) • B d d)) =
    (e^3)⁻¹ • (a - A x - (1/2:ℝ) • B x x - (1/6:ℝ) • C x x x) +
      (A v + ((1/2:ℝ) • (B u y + B d u) + (1/6:ℝ) • C y y y)) := by
  dsimp only
  apply (smul_right_injective F (pow_ne_zero 3 he))
  dsimp only
  rw [smul_inv_smul₀ (pow_ne_zero 3 he),smul_add (e^3),smul_inv_smul₀ (pow_ne_zero 3 he)]
  simp only [map_smul,map_add,smul_apply,add_apply]
  module

theorem third_trial {f : ℝ → E → E} {S : Set ℝ} {D W V : ℝ → E}
    (compact : IsCompact S)
    (smooth : ∀ t ∈ S, ContDiffAt ℝ 3 (Function.uncurry f) (t,0))
    (zero : ∀ t ∈ S, f t 0 = 0)
    (cd : Continuous D) (cw : Continuous W) (cv : Continuous V)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S,
      let A := fderiv ℝ (Function.uncurry f) (t,0)
      let B := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t,0)
      let C := fderiv ℝ (fderiv ℝ (fderiv ℝ (Function.uncurry f))) (t,0)
      let d := ((0:ℝ),D t)
      let w := ((0:ℝ),W t)
      ‖(e^3)⁻¹ • (f t (e • D t + e^2 • W t + e^3 • V t) - e • A d -
        e^2 • (A (0,W t) + (1/2:ℝ) • B d d)) -
        (A (0,V t) + ((1/2:ℝ) • (B w d + B d w) + (1/6:ℝ) • C d d d))‖ < η := by
  let d := fun t => ((0:ℝ),D t)
  let w := fun t => ((0:ℝ),W t)
  let v := fun t => ((0:ℝ),V t)
  let u := fun t (e : ℝ) => w t + e • v t
  let y := fun t (e : ℝ) => d t + e • u t e
  let Y := fun p : ℝ × ℝ => y p.1 p.2
  have cy : Continuous Y := by unfold Y y u d w v; fun_prop
  let a := fun t : ℝ => (t,(0:E))
  let A := fderiv ℝ (Function.uncurry f)
  let B := fderiv ℝ A
  let C := fderiv ℝ B
  let G := fun t e => (1/2:ℝ) • (B (a t) (u t e) (y t e) + B (a t) (d t) (u t e)) +
    (1/6:ℝ) • C (a t) (y t e) (y t e) (y t e)
  have cg (t) (ht : t ∈ S) : ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t,0) := by
    have h1 : ContDiffAt ℝ 2 A (a t) := (smooth t ht).fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 B (a t) := h1.fderiv_right (by norm_num)
    have ca : ContinuousAt (fun p : ℝ × ℝ => a p.1) (t,0) := by unfold a; fun_prop
    have cb : ContinuousAt (fun p : ℝ × ℝ => B (a p.1)) (t,0) :=
      h2.continuousAt.comp (f := fun p : ℝ × ℝ => a p.1) ca
    have cc :=
      (h2.continuousAt_fderiv one_ne_zero).comp (f := fun p : ℝ × ℝ => a p.1) ca
    have cu : ContinuousAt (fun p : ℝ × ℝ => u p.1 p.2) (t,0) := by unfold u w v; fun_prop
    have ct : ContinuousAt (fun p : ℝ × ℝ => d p.1) (t,0) := by unfold d; fun_prop
    exact (continuousAt_const.smul (((cb.clm_apply cu).clm_apply cy.continuousAt).add
      ((cb.clm_apply ct).clm_apply cu))).add (continuousAt_const.smul
        (((cc.clm_apply cy.continuousAt).clm_apply cy.continuousAt).clm_apply cy.continuousAt))
  have eg := tube compact (fun t e => ‖G t e - G t 0‖ < η/2) (by
    intro t ht
    have cp : ContinuousAt (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (t,0) := by fun_prop
    have c0 := (cg t ht).comp (f := fun p : ℝ × ℝ => (p.1,(0:ℝ))) cp
    exact ((cg t ht).sub c0).norm.eventually (gt_mem_nhds (by simpa using half_pos hη)))
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn d S from (show Continuous d by unfold d; fun_prop).continuousOn)
  let K := |M|+1
  have hk : 0 < K := by unfold K; positivity
  have ey := tube compact (fun t e => ‖y t e‖ < K) (by
    intro t ht
    refine (cy.continuousAt (x := (t,0))).norm.eventually (gt_mem_nhds ?_)
    simpa [Y,y,K] using (hM t ht).trans_lt (show M < |M|+1 by linarith [le_abs_self M]))
  let b := η/2/K^3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,htay⟩ := local_third (f := Function.uncurry f)
    (compact.image (show Continuous a by unfold a; fun_prop))
    (by rintro _ ⟨t,ht,rfl⟩; exact smooth t ht)
    (by rintro _ ⟨t,ht,rfl⟩; exact zero t ht) hb
  have es : ∀ᶠ e in 𝓝[≠] (0:ℝ), ‖e‖ * K < δ :=
    ((continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [eg,ey,es,self_mem_nhdsWithin] with e hG hy hs he t ht
  change e ≠ 0 at he
  let x := e • y t e
  have hx : ‖x‖ < δ := by
    unfold x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hy t ht).le (norm_nonneg e)).trans_lt hs
  have ha := htay (a t) ⟨t,ht,rfl⟩ x hx
  let R := Function.uncurry f (a t + x) - A (a t) x - (1/2:ℝ) • B (a t) x x -
    (1/6:ℝ) • C (a t) x x x
  have hr : ‖(e^3)⁻¹ • R‖ ≤ η/2 := by
    rw [norm_smul,norm_inv,norm_pow]
    apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
    rw [show ‖x‖ = ‖e‖ * ‖y t e‖ from norm_smul _ _,mul_pow]
    calc
      _ ≤ (‖e‖^3)⁻¹ * (b * (‖e‖^3 * K^3)) := by gcongr; exact (hy t ht).le
      _ = η/2 := by unfold b; field_simp
  have ex : a t + x = (t,e • D t + e^2 • W t + e^3 • V t) := by
    ext <;> simp [a,x,y,u,d,w,v]
    module
  have eq := trial_identity (A (a t)) (B (a t)) (C (a t)) (d t) (w t) (v t)
    (Function.uncurry f (a t+x)) he
  change (e^3)⁻¹ • (Function.uncurry f (a t+x) - _ - _) =
    (e^3)⁻¹ • R + (A (a t) (v t) + G t e) at eq
  have g0 : G t 0 = (1/2:ℝ) • (B (a t) (w t) (d t) + B (a t) (d t) (w t)) +
      (1/6:ℝ) • C (a t) (d t) (d t) (d t) := by simp [G,y,u]
  rw [ex] at eq
  have bound := (norm_add_le ((e^3)⁻¹ • R) (G t e - G t 0)).trans_lt
    ((add_lt_add_of_le_of_lt hr (hG t ht)).trans_eq (add_halves η))
  rw [← add_sub_add_left_eq_sub (G t e) (G t 0) (A (a t) (v t)),← add_sub_assoc,← eq,g0] at bound
  exact bound

end PlasmaLean.Circular.SecondFlow
