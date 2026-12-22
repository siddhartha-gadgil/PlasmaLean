/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalPair

/-! # Interior regularity of the exterior harmonic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

open InnerProductSpace
open scoped Laplacian

theorem HarmonicSide.vacuum {D : Set Space} (a : HarmonicSide D) {U : Set Space}
    (op : IsOpen U) (sub : U ⊆ D) : VacuumField U a.Y := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have e : EqOn (fderiv ℝ a.u) (L ∘ a.Y) U := fun x hx =>
    ContinuousLinearMap.ext (a.grad x (sub hx))
  have cu : ContDiffOn ℝ 2 a.u U := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen op]
    exact ⟨(a.cu.differentiable one_ne_zero).differentiableOn,by simp,
      (L.contDiff.comp a.cy).contDiffOn.congr e⟩
  have lap (x) (hx : x ∈ U) : Δ a.u x = 0 := by
    have ev : fderiv ℝ a.u =ᶠ[𝓝 x] L ∘ a.Y := Filter.mem_of_superset (op.mem_nhds hx) e
    rw [laplacian_eq_sum_fderiv_fderiv,ev.fderiv_eq,
      fderiv_comp x L.differentiableAt (a.cy.differentiable one_ne_zero x),L.fderiv]
    have h := a.harm x (sub hx)
    unfold fieldDiv divOp at h
    change ∑ j, inner ℝ (fderiv ℝ a.Y x (coordVec j)) (coordVec j) = 0
    simpa [coordVec,EuclideanSpace.inner_single_right] using h
  have har : HarmonicOnNhd a.u U := fun x hx =>
    ⟨cu.contDiffAt (op.mem_nhds hx),Filter.mem_of_superset (op.mem_nhds hx) lap⟩
  have grad : EqOn (gradient a.u) a.Y U := by
    intro x hx
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans (a.grad x (sub hx) v)
  refine ⟨op,((analyticOnNhd_gradient har.analyticOnNhd).congr op grad).contDiffOn
    op.uniqueDiffOn,fun x hx => a.harm x (sub hx),?_⟩
  intro x hx
  have ev : gradient a.u =ᶠ[𝓝 x] a.Y := Filter.mem_of_superset (op.mem_nhds hx) grad
  rw [fieldCurl,← ev.fderiv_eq]
  exact QSLinear.curlOp_fderiv_gradient (cu.contDiffAt (op.mem_nhds hx))

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
