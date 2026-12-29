/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidRecenter

/-! # Taking the prescribed unit circle as the centre of a labelled torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

open TauCeti

/-- The geometric unit circle as a map defined on the angle circle. -/
def spine (v : Circle) : Space := pack v 1

/-- The new notation agrees pointwise with the physical axis. -/
theorem spine_eq (t : ℝ) : spine (Circle.exp t) = circle t := by
  rw [spine,← point_pack]
  simp [point]

/-- The unit circle in this parametrization traces exactly the specified axis. -/
theorem spine_range : range spine = mirrorAxis := by
  apply Subset.antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨a,rfl⟩ := Circle.exp_surjective v
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos a (-π)
    rw [show -π + 2*π = π by ring] at hk
    refine ⟨_,Ico_subset_Icc_self hk,?_⟩
    rw [← spine_eq]
    apply congrArg spine
    exact Circle.exp_eq_exp.mpr ⟨-k,by simp [zsmul_eq_mul,sub_eq_add_neg]⟩
  rintro _ ⟨t,_,rfl⟩
  exact ⟨Circle.exp t,spine_eq t⟩

namespace Sweep

variable (d : Sweep R z)

/-- Locate the centre of the geometric axis continuously in each parameter disk. -/
theorem center_section (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (a : mirrorAxis ⊆ core R z) :
    ∃ f : Circle → ℂ, Continuous f ∧ ∃ h : ∀ u, ‖f u‖ < 1,
      ∀ u, d.place (recenter_all h (0,u)) = spine u := by
  have cover (u : Circle) : spine u ∈ d.place '' inside :=
    d.cover e pr cp (a (spine_range ▸ mem_range_self u))
  choose p hp he using cover
  have c : Continuous p := by
    rw [(d.place_cont.isClosedEmbedding (d.place_inj pr)).isEmbedding.continuous_iff,
      show d.place ∘ p = spine from funext he]
    exact pack_cont.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun u => (p u).1.val,continuous_subtypeVal.comp c.fst,hp,fun u => ?_⟩
  have v : (p u).2 = u := (pack_inj (d.pos pr _ _) (by simp : 0 < (1:ℂ).re) (he u)).1
  rw [← he]
  apply congrArg d.place
  refine Prod.ext (Subtype.ext ?_) v.symm
  simp [recenter_all,recenter_disk_apply]

end Sweep

/-- The axis and all the boundary labels are realized by the same embedding. -/
def Centered (R z : ℝ → ℝ → ℝ) : Prop :=
  ∃ Φ : SolidTorus → Space, IsSolidTorusNeighborhood spine Φ ∧ Φ '' inside = core R z ∧
    range Φ = closure (core R z) ∧ frontier (core R z) = range (torusMap R z) ∧
    (∀ t, Φ (0,Circle.exp t) = circle t) ∧
    ∀ a t, Φ (SolidTorus.boundaryInclusion (Circle.exp a,Circle.exp t)) = torusMap R z (a,t)

/-- The given axis is a topological core circle, with every angular label fixed. -/
theorem centered (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (a : mirrorAxis ⊆ core R z) :
    Centered R z := by
  obtain ⟨d⟩ := sweep e
  obtain ⟨f,c,h,q⟩ := d.center_section e pr cp a
  have ne : (core R z).Nonempty := ⟨_,a ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩⟩
  let Φ := d.place ∘ recenter_all h
  have j : IsClosedEmbedding Φ := (d.place_cont.comp (recenter_cont h c)).isClosedEmbedding
    ((d.place_inj pr).comp (recenter_bij h).1)
  have eq : Φ '' inside = core R z := by
    unfold Φ
    rw [image_comp,recenter_inside,d.exact_image e pr cp ne]
  refine ⟨Φ,⟨j.isEmbedding,q,?_⟩,eq,?_,boundary e cp ne,
    fun t => (q _).trans (spine_eq t),fun m t => ?_⟩
  · change IsOpen (Φ '' inside)
    rw [eq]
    exact e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  · rw [← eq,j.closure_image_eq,inside,SolidTorus.closure_setOf_norm_lt_one,image_univ]
  unfold Φ
  rw [Function.comp_apply,recenter_rim h (mem_range_self _),d.boundary_label e]

/-- Forgetting the centre line retains the full filled-torus conclusion. -/
theorem Centered.filled (h : Centered R z) : Filled R z := by
  obtain ⟨Φ,j,q,r,s,_,t⟩ := h
  exact ⟨Φ,j.isEmbedding.continuous.isClosedEmbedding j.isEmbedding.injective,q,r,s,t⟩

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
