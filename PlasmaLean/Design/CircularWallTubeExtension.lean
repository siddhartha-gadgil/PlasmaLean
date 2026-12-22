/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFaceExtension

/-! # A common tubular domain for periodic scalar extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open scoped Manifold

theorem CurvedFace.tube_extension (i : CurvedFace) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : BoxPoint → ℝ, ContDiff ℝ 2 u →
      (∀ r p q, i.toTestFace.map p = i.toTestFace.map q → u (r,p) = u (r,q)) →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ r : ℝ, |r| < d → ∀ q, f (i.tube (r,q)) = u (r,q) := by
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  let K := range i.toTestFace.map
  let V := {x : Space | ∃ D : Space → BoxPoint, ∀ᶠ y in 𝓝 x,
    ContDiffAt ℝ 2 D y ∧ |(D y).1| < a ∧ i.tube (D y) = y}
  have sub : K ⊆ interior V := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
    have base : D (i.toTestFace.map q) = (0,q) := by
      simpa [tube,ray] using left.self_of_nhds
    have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
      an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
    have cd : ContDiffAt ℝ 2 D (i.toTestFace.map q) := an.contDiffAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((cd.eventually (by simp)).and (small.and right)).eventually_nhds] with x hx
    exact ⟨D,hx⟩
  have cp : IsCompact K := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨b,pb,inc⟩ := cp.exists_cthickening_subset_open isOpen_interior sub
  let d := min a b
  have near (r : ℝ) (hr : |r| < d) (q : Plane) : i.tube (r,q) ∈ cthickening b K := by
    apply mem_cthickening_of_dist_le _ (i.toTestFace.map q) _ _ (mem_range_self _)
    simp only [tube,ray,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,i.unit,mul_one,
      Real.norm_eq_abs]
    exact hr.le.trans (min_le_right _ _)
  refine ⟨d,lt_min pa pb,?_⟩
  intro u c per
  let t := fun x : Space => {z : ℝ | ∀ r, |r| < d → ∀ q, i.tube (r,q) = x → z = u (r,q)}
  have cv (x) : Convex ℝ (t x) := by
    intro y hy z hz l m _ _ e r hr q hq
    rw [hy r hr q hq,hz r hr q hq,← add_smul,e,one_smul]
  have patch (x) : ∃ U ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ cthickening b K
    · obtain ⟨D,m⟩ := (show x ∈ V from interior_subset (inc hx))
      refine ⟨_,m,u ∘ D,fun y hy => (c.contDiffAt.comp y hy.1).contDiffWithinAt,?_⟩
      intro y hy r hr q hq
      obtain ⟨e,h⟩ := sep (D y).1 r hy.2.1 (hr.trans_le (min_le_left _ _)) (D y).2 q
        (hy.2.2.trans hq.symm)
      change u ((D y).1,(D y).2) = _
      rw [e]
      exact per _ _ _ h
    · exact ⟨_,isClosed_cthickening.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,
        fun _ hy r hr q hq => False.elim (hy (hq ▸ near r hr q))⟩
  obtain ⟨f,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n := 2) cv
    (fun x => by
      obtain ⟨U,hu,g,reg,m⟩ := patch x
      exact ⟨U,hu,g,reg.contMDiffOn,m⟩)
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,fun r hr q => h _ r hr q rfl⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
