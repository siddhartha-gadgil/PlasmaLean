/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedCost

/-! # Uniform Piola cost near the reference geometry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields

/-- For every fixed cost factor above one, all sufficiently small displacements
in a compactly supported smooth graph family obey the bound simultaneously. -/
theorem graph_distortion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}
    (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) {C : ℝ} (hc : 1 < C) :
    ∀ᶠ t in 𝓝 (0:X), ∀ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + D t y) →
      ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C := by
  let I := ContinuousLinearMap.id ℝ Space
  have inv : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have di : I.det = 1 := LinearMap.det_id
  have con : ContinuousAt (fun A : Space →L[ℝ] Space => |A.det| * ‖A.inverse‖^2) I :=
    ContinuousLinearMap.continuous_det.continuousAt.abs.mul
      ((inv.contDiffAt_map_inverse (n := 1)).continuousAt.norm.pow 2)
  have hi : |I.det| * ‖I.inverse‖^2 < C := by
    rw [di]
    simpa [I] using hc
  obtain ⟨V,hV,op,hv⟩ := _root_.mem_nhds_iff.mp (con.eventually (gt_mem_nhds hi))
  let U := (Function.uncurry (jac D)) ⁻¹' V
  have ou : IsOpen U := op.preimage (jac_smooth D sm).continuous
  have sub : ({0} : Set X) ×ˢ L ⊆ U := by
    rintro ⟨t,x⟩ ⟨rfl : t = 0,_⟩
    change jac D 0 x ∈ V
    rwa [jac_zero]
  obtain ⟨W,Z,ow,_,ww,zz,inc⟩ := generalized_tube_lemma isCompact_singleton cp ou sub
  filter_upwards [ow.mem_nhds (ww (mem_singleton _))] with t ht
  intro Ψ e x
  have m : fderiv ℝ Ψ x ∈ V := by
    by_cases hx : x ∈ L
    · rw [show ⇑Ψ = _ from funext e]
      exact inc (show (t,x) ∈ W ×ˢ Z from ⟨ht,zz hx⟩)
    have q : (⇑Ψ) =ᶠ[𝓝 x] id := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [e y,fix t y hy]
    rw [q.fderiv_eq, fderiv_id]
    exact hv
  exact le_of_lt (hV m)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
