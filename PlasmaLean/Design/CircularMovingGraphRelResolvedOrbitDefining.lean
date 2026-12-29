/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitAnalytic

/-! # A twice differentiable defining function near the whole marked torus -/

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

def near_level (K : Plane → Space) (h : Space → ℝ) :=
  interior {x : Space | ∃ y ∈ range K, dist x y ≤ |h x|}

theorem level_of_face (i : CurvedFace) :
    ∃ h : Space → ℝ, ContDiff ℝ 2 h ∧ (∀ q, h (i.toTestFace.map q) = 0) ∧
      range i.toTestFace.map ⊆ near_level i.toTestFace.map h := by
  obtain ⟨d,p,a⟩ := i.tube_extension
  obtain ⟨h,c,g⟩ := a Prod.fst contDiff_fst (fun _ _ _ _ => rfl)
  have z (q : Plane) : h (i.toTestFace.map q) = 0 := by
    simpa [CurvedFace.tube,CurvedFace.ray] using g 0 (by simpa using p) q
  refine ⟨h,c,z,?_⟩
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

theorem defining (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) :
    ∃ h : Space → ℝ, ContDiff ℝ 2 h ∧ (∀ q, h (Forms.torusMap R Z q) = 0) ∧
      range (Forms.torusMap R Z) ⊆ near_level (Forms.torusMap R Z) h := by
  obtain ⟨i,t⟩ := as_face e a w
  rw [← t]
  exact level_of_face i

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
