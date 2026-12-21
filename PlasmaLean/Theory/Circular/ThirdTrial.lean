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

private theorem tube {X : Type*} [TopologicalSpace X] {S : Set X} (compact : IsCompact S)
    (P : X → ℝ → Prop)
    (h : ∀ t ∈ S, ∀ᶠ p in 𝓝 (t,(0:ℝ)), P p.1 p.2) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ S, P t e := by
  let U := {p : X × ℝ | P p.1 p.2}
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

/-- Uniform cubic trial residual for a compact family of times and directions. -/
theorem third_trial_family {f : ℝ → E → E} {P : Type*} [TopologicalSpace P]
    {S : Set P} {t : P → ℝ} {D W V : P → E}
    (compact : IsCompact S) (ct : Continuous t)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 3 (Function.uncurry f) (t z,0))
    (zero : ∀ z ∈ S, f (t z) 0 = 0)
    (cd : Continuous D) (cw : Continuous W) (cv : Continuous V)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S,
      let A := fderiv ℝ (Function.uncurry f) (t z,0)
      let B := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t z,0)
      let C := fderiv ℝ (fderiv ℝ (fderiv ℝ (Function.uncurry f))) (t z,0)
      let d := ((0:ℝ),D z)
      let w := ((0:ℝ),W z)
      ‖(e^3)⁻¹ • (f (t z) (e • D z + e^2 • W z + e^3 • V z) - e • A d -
        e^2 • (A (0,W z) + (1/2:ℝ) • B d d)) -
        (A (0,V z) + ((1/2:ℝ) • (B w d + B d w) + (1/6:ℝ) • C d d d))‖ < η := by
  let d := fun z => ((0:ℝ),D z)
  let w := fun z => ((0:ℝ),W z)
  let v := fun z => ((0:ℝ),V z)
  let u := fun z (e : ℝ) => w z + e • v z
  let y := fun z (e : ℝ) => d z + e • u z e
  let Y := fun p : P × ℝ => y p.1 p.2
  have cy : Continuous Y := by unfold Y y u d w v; fun_prop
  let a := fun z : P => (t z,(0:E))
  let A := fderiv ℝ (Function.uncurry f)
  let B := fderiv ℝ A
  let C := fderiv ℝ B
  let G := fun z e => (1/2:ℝ) • (B (a z) (u z e) (y z e) + B (a z) (d z) (u z e)) +
    (1/6:ℝ) • C (a z) (y z e) (y z e) (y z e)
  have cg (z) (ht : z ∈ S) : ContinuousAt (fun p : P × ℝ => G p.1 p.2) (z,0) := by
    have h1 : ContDiffAt ℝ 2 A (a z) := (smooth z ht).fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 B (a z) := h1.fderiv_right (by norm_num)
    have ca : ContinuousAt (fun p : P × ℝ => a p.1) (z,0) := by unfold a; fun_prop
    have cb : ContinuousAt (fun p : P × ℝ => B (a p.1)) (z,0) :=
      h2.continuousAt.comp (f := fun p : P × ℝ => a p.1) ca
    have cc :=
      (h2.continuousAt_fderiv one_ne_zero).comp (f := fun p : P × ℝ => a p.1) ca
    have cu : ContinuousAt (fun p : P × ℝ => u p.1 p.2) (z,0) := by unfold u w v; fun_prop
    have cdp : ContinuousAt (fun p : P × ℝ => d p.1) (z,0) := by unfold d; fun_prop
    exact (continuousAt_const.smul (((cb.clm_apply cu).clm_apply cy.continuousAt).add
      ((cb.clm_apply cdp).clm_apply cu))).add (continuousAt_const.smul
        (((cc.clm_apply cy.continuousAt).clm_apply cy.continuousAt).clm_apply cy.continuousAt))
  have eg := tube compact (fun z e => ‖G z e - G z 0‖ < η/2) (by
    intro z ht
    have cp : ContinuousAt (fun p : P × ℝ => (p.1,(0:ℝ))) (z,0) := by fun_prop
    have c0 := (cg z ht).comp (f := fun p : P × ℝ => (p.1,(0:ℝ))) cp
    exact ((cg z ht).sub c0).norm.eventually (gt_mem_nhds (by simpa using half_pos hη)))
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn d S from (show Continuous d by unfold d; fun_prop).continuousOn)
  let K := |M|+1
  have hk : 0 < K := by unfold K; positivity
  have ey := tube compact (fun z e => ‖y z e‖ < K) (by
    intro z ht
    refine (cy.continuousAt (x := (z,0))).norm.eventually (gt_mem_nhds ?_)
    simpa [Y,y,K] using (hM z ht).trans_lt (show M < |M|+1 by linarith [le_abs_self M]))
  let b := η/2/K^3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ,hδ,htay⟩ := local_third (f := Function.uncurry f)
    (compact.image (show Continuous a by unfold a; fun_prop))
    (by rintro _ ⟨z,ht,rfl⟩; exact smooth z ht)
    (by rintro _ ⟨z,ht,rfl⟩; exact zero z ht) hb
  have es : ∀ᶠ e in 𝓝[≠] (0:ℝ), ‖e‖ * K < δ :=
    ((continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [eg,ey,es,self_mem_nhdsWithin] with e hG hy hs he z ht
  change e ≠ 0 at he
  let x := e • y z e
  have hx : ‖x‖ < δ := by
    unfold x
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hy z ht).le (norm_nonneg e)).trans_lt hs
  have ha := htay (a z) ⟨z,ht,rfl⟩ x hx
  let R := Function.uncurry f (a z + x) - A (a z) x - (1/2:ℝ) • B (a z) x x -
    (1/6:ℝ) • C (a z) x x x
  have hr : ‖(e^3)⁻¹ • R‖ ≤ η/2 := by
    rw [norm_smul,norm_inv,norm_pow]
    apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
    rw [show ‖x‖ = ‖e‖ * ‖y z e‖ from norm_smul _ _,mul_pow]
    calc
      _ ≤ (‖e‖^3)⁻¹ * (b * (‖e‖^3 * K^3)) := by gcongr; exact (hy z ht).le
      _ = η/2 := by unfold b; field_simp
  have ex : a z + x = (t z,e • D z + e^2 • W z + e^3 • V z) := by
    ext <;> simp [a,x,y,u,d,w,v]
    module
  have eq := trial_identity (A (a z)) (B (a z)) (C (a z)) (d z) (w z) (v z)
    (Function.uncurry f (a z+x)) he
  change (e^3)⁻¹ • (Function.uncurry f (a z+x) - _ - _) =
    (e^3)⁻¹ • R + (A (a z) (v z) + G z e) at eq
  have g0 : G z 0 = (1/2:ℝ) • (B (a z) (w z) (d z) + B (a z) (d z) (w z)) +
      (1/6:ℝ) • C (a z) (d z) (d z) (d z) := by simp [G,y,u]
  rw [ex] at eq
  have bound := (norm_add_le ((e^3)⁻¹ • R) (G z e - G z 0)).trans_lt
    ((add_lt_add_of_le_of_lt hr (hG z ht)).trans_eq (add_halves η))
  rw [← add_sub_add_left_eq_sub (G z e) (G z 0) (A (a z) (v z)),← add_sub_assoc,← eq,g0] at bound
  exact bound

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
        (A (0,V t) + ((1/2:ℝ) • (B w d + B d w) + (1/6:ℝ) • C d d d))‖ < η :=
  third_trial_family (t := id) compact continuous_id smooth zero cd cw cv η hη

end PlasmaLean.Circular.SecondFlow
