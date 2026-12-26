/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPrimitive

/-! # Gluing boundary primitives while retaining the continuous gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Filter Topology Set Fields
open scoped Manifold

variable {D : Set Space} {u : Space → ℝ} {W : Space → Space}

/-- A local extension germ of the primitive at a given boundary point. -/
def Patch (D : Set Space) (u : Space → ℝ) (x : Space) : Prop :=
  ∃ f : Space → ℝ, ContDiffAt ℝ 1 f x ∧ ∀ᶠ y in 𝓝 x, y ∈ D → f y = u y

/-- Extend an interior primitive by smooth partition of unity from local patches.
Continuity fixes the derivative throughout the closure. -/
theorem glue_primitive (op : IsOpen D) (du : ∀ x ∈ D, HasFDerivAt u (innerSL ℝ (W x)) x)
    (cw : Continuous W) (boundary : ∀ x ∈ frontier D, Patch D u x) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ EqOn f u D ∧
      ∀ x ∈ closure D, HasFDerivAt f (innerSL ℝ (W x)) x := by
  have ct : Continuous (fun x => innerSL ℝ (W x)) := (innerSL ℝ).continuous.comp cw
  have cu : ContDiffOn ℝ 1 u D := by
    rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_zero]
    exact ⟨fun x hx => (du x hx).differentiableAt.differentiableWithinAt,by simp,
      ct.continuousOn.congr fun x hx => (du x hx).fderiv⟩
  let t := fun x => {a : ℝ | x ∈ D → a = u x}
  have cv (x) : Convex ℝ (t x) := by
    intro a ha b hb r s _ _ e h
    rw [ha h,hb h,← add_smul,e,one_smul]
  have localPatch (x) : ∃ U ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiffOn ℝ 1 g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ D
    · exact ⟨D,op.mem_nhds hx,u,cu,fun _ _ _ => rfl⟩
    by_cases h : x ∈ closure D
    · obtain ⟨f,cf,ef⟩ := boundary x (by rw [op.frontier_eq]; exact ⟨h,hx⟩)
      exact ⟨_,(cf.eventually (by simp)).and ef,f,fun y hy => hy.1.contDiffWithinAt,
        fun y hy => hy.2⟩
    · exact ⟨_,isClosed_closure.isOpen_compl.mem_nhds h,fun _ => 0,contDiffOn_const,
        fun _ hy hD => False.elim (hy (subset_closure hD))⟩
  obtain ⟨f,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n := 1) cv
    (fun x => by
      obtain ⟨U,hU,g,cg,m⟩ := localPatch x
      exact ⟨U,hU,g,cg.contMDiffOn,m⟩)
  have cf : ContDiff ℝ 1 (f : Space → ℝ) := contMDiff_iff_contDiff.mp f.contMDiff
  have eq : EqOn (f : Space → ℝ) u D := fun x hx => h x hx
  have deq : EqOn (fderiv ℝ (f : Space → ℝ)) (fun x => innerSL ℝ (W x)) D := by
    intro x hx
    exact ((du x hx).congr_of_eventuallyEq (eq.eventuallyEq_of_mem (op.mem_nhds hx))).fderiv
  refine ⟨f,cf,eq,fun x hx => ?_⟩
  rw [← show fderiv ℝ (f : Space → ℝ) x = innerSL ℝ (W x) from
    deq.closure (cf.continuous_fderiv one_ne_zero) ct hx]
  exact (cf.differentiable one_ne_zero x).hasFDerivAt

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
