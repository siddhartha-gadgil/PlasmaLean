/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphResponse

/-! # Ambient diffeomorphisms for small compactly supported perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

/-- Joint regularity and fixed compact support yield a uniform displacement derivative bound. -/
theorem graph_small_derivative (cp : IsCompact L) (fix : ∀ x y, y ∉ L → D x y = 0)
    (c : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2)) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ y, ‖fderiv ℝ (D x) y‖ < 1/2 := by
  have h : Continuous (fun p : X × Space => fderiv ℝ (D p.1) p.2) := by
    have H : ContDiff ℝ 2 (Function.uncurry (fun p : X × Space => D p.1)) :=
      c.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (H.fderiv (n := 1) contDiff_snd (by norm_num)).continuous
  let U := {p : X × Space | ‖fderiv ℝ (D p.1) p.2‖ < 1/2}
  have op : IsOpen U := isOpen_lt h.norm continuous_const
  have sub : ({0} : Set X) ×ˢ L ⊆ U := by
    rintro ⟨x,y⟩ ⟨rfl : x = 0,_⟩
    change ‖fderiv ℝ (D 0) y‖ < 1/2
    rw [map_zero,Pi.zero_def,fderiv_const_apply,norm_zero]
    norm_num
  obtain ⟨V,W,ov,_,v,w,inc⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  filter_upwards [ov.mem_nhds (v (mem_singleton _))] with x hx y
  by_cases hy : y ∈ L
  · change (x,y) ∈ U
    exact inc (show (x,y) ∈ V ×ˢ W from ⟨hx,w hy⟩)
  have eq : D x =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (show y ∈ Lᶜ from hy)] with z hz
    exact fix x z hz
  rw [eq.fderiv_eq,fderiv_const_apply,norm_zero]
  norm_num

/-- A sufficiently small displacement in a compactly supported C² family induces a
global C² diffeomorphism of ambient space. -/
theorem graph_diffeo (cp : IsCompact L) (fix : ∀ x y, y ∉ L → D x y = 0)
    (c : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2)) :
    ∀ᶠ x in 𝓝 (0 : X), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
      ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm := by
  filter_upwards [graph_small_derivative D cp fix c] with x hx
  have cx : ContDiff ℝ 2 (D x) := c.comp (contDiff_const.prodMk contDiff_id)
  have dx := cx.differentiable (by norm_num)
  let I := ContinuousLinearEquiv.refl ℝ Space
  let F := fun y => y + D x y
  have app : ApproximatesLinearOn F (I : Space →L[ℝ] Space) univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    have eq : F - ⇑(I : Space →L[ℝ] Space) = D x := by
      funext y
      exact add_sub_cancel_left y (D x y)
    rw [eq]
    apply LipschitzWith.lipschitzOnWith
    apply lipschitzWith_of_nnNorm_fderiv_le dx
    intro y
    exact NNReal.coe_le_coe.mp (by simpa using (hx y).le)
  have b : (1/2 : ℝ≥0) < ‖(I.symm : Space →L[ℝ] Space)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ Space‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    norm_num
  let Φ := app.toHomeomorph F (.inr b)
  have cΦ : ContDiff ℝ 2 Φ := contDiff_id.add cx
  refine ⟨Φ,fun _ => rfl,cΦ,?_⟩
  have small (y : Space) : ‖-fderiv ℝ (D x) y‖ < 1 := by
    rw [norm_neg]
    exact (hx y).trans (by norm_num)
  apply Φ.contDiff_symm (f₀' := fun y =>
    ContinuousLinearEquiv.ofUnit (Units.oneSub _ (small y))) _ cΦ
  intro y
  change HasFDerivAt F (1 - -fderiv ℝ (D x) y) y
  rw [sub_neg_eq_add]
  exact (hasFDerivAt_id y).add (dx y).hasFDerivAt

end PlasmaLean.Circular.Construction.Flow.Persist
