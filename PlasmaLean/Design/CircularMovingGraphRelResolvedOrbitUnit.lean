/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitSpectra

/-! # Distance to the physical sheet from a defining function of unit slope -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}


theorem unit_slope (i : CurvedFace) {h : Space → ℝ} (c : ContDiff ℝ 2 h)
    {d : ℝ} (p : 0 < d) (g : ∀ a, |a| < d → ∀ q, h (i.tube (a,q)) = a)
    (q : Plane) : ‖gradient h (i.toTestFace.map q)‖ = 1 := by
  have zero : i.tube (0,q) = i.toTestFace.map q := by
    simp [CurvedFace.tube,CurvedFace.ray]
  have dt := (i.tube_analytic i.normal_analytic (0,q) trivial).differentiableAt.hasFDerivAt
  have l := ((c.differentiable (by norm_num)) (i.tube (0,q))).hasFDerivAt.comp (0,q) dt
  have e : h ∘ i.tube =ᶠ[𝓝 ((0:ℝ),q)] Prod.fst := by
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds (by simpa using p :
      |((0:ℝ),q).1| < d))] with u v
    exact g _ v u.2
  have eq := l.unique ((hasFDerivAt_fst (𝕜 := ℝ)).congr_of_eventuallyEq e)
  rw [zero] at eq
  have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q)
  have idn : gradient h (i.toTestFace.map q) = (-i.N q) := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨u,rfl⟩ := sur v
    have a := DFunLike.congr_fun eq u
    change fderiv ℝ h (i.toTestFace.map q) (fderiv ℝ i.tube (0,q) u) = u.1 at a
    rw [inner_gradient_left,a,i.tube_deriv i.normal_analytic,inner_add_right,
      inner_neg_left,real_inner_comm (fderiv ℝ i.toTestFace.map q u.2) (i.N q),i.normal,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,i.unit]
    ring
  rw [idn,norm_neg,i.unit]

theorem unit_level (i : CurvedFace) :
    ∃ h : Space → ℝ, ContDiff ℝ 2 h ∧ (∀ q, h (i.toTestFace.map q) = 0) ∧
      (∀ q, ‖gradient h (i.toTestFace.map q)‖ = 1) ∧
      range i.toTestFace.map ⊆ near_level i.toTestFace.map h := by
  obtain ⟨d,p,a⟩ := i.tube_extension
  obtain ⟨h,c,g⟩ := a Prod.fst contDiff_fst (fun _ _ _ _ => rfl)
  have z (q : Plane) : h (i.toTestFace.map q) = 0 := by
    simpa [CurvedFace.tube,CurvedFace.ray] using g 0 (by simpa using p) q
  refine ⟨h,c,z,unit_slope i c p g,?_⟩
  rintro _ ⟨q,rfl⟩
  obtain ⟨D,j,l,r,_⟩ := i.tube_inverse q
  have b : D (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
  have v : ∀ᶠ x in 𝓝 (i.toTestFace.map q), |(D x).1| < d :=
    j.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [b] using p))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [v,r] with x o t
  refine ⟨i.toTestFace.map (D x).2,mem_range_self _,?_⟩
  have s : h x = (D x).1 := (congrArg h t.symm).trans (g _ o (D x).2)
  rw [s,dist_eq_norm]
  have w : x - i.toTestFace.map (D x).2 = (D x).1 • (-i.N (D x).2) :=
    sub_eq_iff_eq_add'.mpr t.symm
  rw [w,norm_smul,norm_neg,i.unit,Real.norm_eq_abs,mul_one]

theorem unit_defining (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) :
    ∃ h : Space → ℝ, ContDiff ℝ 2 h ∧ (∀ q, h (Forms.torusMap R Z q) = 0) ∧
      (∀ q, ‖gradient h (Forms.torusMap R Z q)‖ = 1) ∧
      range (Forms.torusMap R Z) ⊆ near_level (Forms.torusMap R Z) h := by
  obtain ⟨i,t⟩ := as_face e a w
  rw [← t]
  exact unit_level i

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
