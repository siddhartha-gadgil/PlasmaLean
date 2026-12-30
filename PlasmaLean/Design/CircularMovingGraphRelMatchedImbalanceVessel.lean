/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceLocal

/-! # Pressure, solenoidality, and winding curl throughout the vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


theorem pressure_terms (J : Gaps u) (r : ℝ) :
    J.pressure r = term (inside v) (32-28.8) r J.F + term (outsideRegion v) 28.8 r J.G := by
  funext y
  rw [Gaps.pressure,trial,Pi.add_apply,term,term]
  ring

theorem pressure_smooth (J : Gaps u) (h : 0 < r) : ContDiff ℝ ∞ (J.pressure r) := by
  rw [pressure_terms]
  exact (term_smooth (innerFace v) h J.first).add (term_smooth (outerFace v) h J.last)

theorem pressure_gradient (J : Gaps u) (h : 0 < r) (x : Space) :
    gradient (J.pressure r) x = gradient (term (inside v) (32-28.8) r J.F) x +
      gradient (term (outsideRegion v) 28.8 r J.G) x := by
  rw [pressure_terms]
  unfold gradient
  rw [fderiv_add ((term_smooth (innerFace v) h J.first).differentiable (by simp) x)
    ((term_smooth (outerFace v) h J.last).differentiable (by simp) x),map_add]

theorem vessel_field (h : 0 < r) (i : x ∈ closure v.W) :
    ContDiffAt ℝ 1 (field v r) x ∧ fieldDiv (field v r) x = 0 ∧
      fieldCurl (field v r) x = fieldCurl (smoothField r (selfField v)) x := by
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  have k : x ∈ Ω := sub (interior_subset (v.wall.wall.inside i))
  have h₁ : ContDiffAt ℝ 1 (smoothField r (selfField v)) x :=
    ((smooth_field h (self_local v)).of_le (by simp)).contDiffAt
  have h₂ : ContDiffAt ℝ 1 v.H x :=
    (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds k)).of_le (by norm_num)
  have t := fderiv_add (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero)
  refine ⟨h₁.add h₂,?_,?_⟩
  · have e (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
      simp [divOp,Finset.sum_add_distrib]
    rw [fieldDiv,field,t,e,← fieldDiv,← fieldDiv,
      div_field h (self_local v) (self_sol v),vac.div_eq_zero _ k,zero_add]
  have e (L M : Space →L[ℝ] Space) : curlOp (L+M) = curlOp L+curlOp M := by
    ext j
    fin_cases j <;> simp [curlOp] <;> ring
  rw [fieldCurl,field,t,e,← fieldCurl,← fieldCurl,vac.curl_eq_zero _ k,add_zero]

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
