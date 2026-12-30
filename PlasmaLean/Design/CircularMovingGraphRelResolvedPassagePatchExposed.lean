/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchOrigin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTracking

/-! # Regularity at a supporting point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

variable {B : Space → Space} {k : Collar B} {U : Set Space}

/-- A supporting point of a tracked zero level is regular. Along the
outward ray its distance from the level grows at least linearly. -/
theorem exposed (d : IsCompact U) (e : U.Nonempty)
    (a : U ⊆ k.sheet) (h : Tracks k U) :
    ∃ x ∈ k.sheet, gradient k.h x ≠ 0 := by
  obtain ⟨v,n⟩ := exists_ne (0 : Space)
  have p := norm_pos_iff.mpr n
  obtain ⟨x,i,j⟩ := d.exists_isMaxOn e
      (show Continuous (fun y : Space => ⟪v,y⟫) from
        continuous_const.inner continuous_id).continuousOn
  obtain ⟨u,z⟩ := a i
  refine ⟨x,a i,?_⟩
  intro g
  let Y := fun t : ℝ => x + t • v
  have c : HasDerivAt Y v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have y : Y 0 = x := by simp [Y]
  have b : HasDerivAt (k.h ∘ Y) 0 0 := by
    have l : DifferentiableAt ℝ k.h (Y 0) := y.symm ▸ (k.radial _ u).differentiableAt
    have r := l.hasFDerivAt.comp_hasDerivAt 0 c
    rwa [y,←inner_gradient_left,g,inner_zero_left] at r
  have l := (b.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).norm
  have t : ∀ᶠ t : ℝ in 𝓝[>] 0, Y t ∈ k.Ω :=
    (c.continuousAt.continuousWithinAt).preimage_mem_nhdsWithin (k.domain.mem_nhds (by rwa [y]))
  obtain ⟨t,⟨r,w⟩,o⟩ := ((eventually_mem_nhdsWithin.and t).and
    (l.eventually (gt_mem_nhds (by simpa using p : ‖(0:ℝ)‖ < ‖v‖)))).exists
  change 0 < t at r
  simp only [zero_add,Function.comp_apply,y,z,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos r, inv_mul_lt_iff₀ r] at o
  obtain ⟨q,kq,m⟩ := h _ (subset_closure w)
  have qx : ⟪v,q⟫ ≤ ⟪v,x⟫ := j kq
  rw [dist_eq_norm] at m
  have f := ((real_inner_le_norm v (Y t-q)).trans
    (mul_le_mul_of_nonneg_left m p.le)).trans_lt (mul_lt_mul_of_pos_left o p)
  dsimp only [Y] at f
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at f
  linarith

/-- A tracked compact target need not coincide with the entire
ambient level. Tracking on the collar itself already suffices. -/
theorem patch (s : IsCompact (closure k.Ω)) (d : IsCompact U) (e : U.Nonempty)
    (a : U ⊆ k.sheet) (h : Tracks k U) : Nonempty (Patch k U) := by
  obtain ⟨x,i,n⟩ := exposed d e a h
  apply at_origin s _ i n
  intro z j
  obtain ⟨y,u,q⟩ := h _ (subset_closure j.1)
  rw [j.2,abs_zero,dist_le_zero] at q
  exact q.symm ▸ u

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
