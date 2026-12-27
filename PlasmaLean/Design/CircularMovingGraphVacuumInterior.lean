/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPoleVacuum
public import PlasmaLean.Design.CircularWallLocalForm
public import PlasmaLean.Design.CircularMovingGraphNearTraces
public import PlasmaLean.Design.CircularMovingGraphExtensionOrder
public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Interior regularity of one-sided vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

open InnerProductSpace Fields.QSRank
open scoped Laplacian

theorem vacuum_interior {U D : Set Space} {B : Space → Space}
    (v : SideVacuum U D B) (op : IsOpen D) (sub : D ⊆ U) : VacuumField D B := by
  have c : ClosedTest D B := ⟨D,op,Subset.rfl,v.contDiffOn.mono sub,v.curl_eq_zero⟩
  refine ⟨op,?_,v.div_eq_zero,v.curl_eq_zero⟩
  intro y hy
  obtain ⟨f,h⟩ := c.local_form y hy
  obtain ⟨V,inc,ov,mem⟩ := _root_.mem_nhds_iff.mp (h.and (op.mem_nhds hy))
  have s : V ⊆ D := fun _ m => (inc m).2
  have cb := v.contDiffOn.mono (s.trans sub)
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have e : EqOn (fderiv ℝ f) (L ∘ B) V := fun x hx =>
    ContinuousLinearMap.ext fun u => ((inc hx).1 u).1
  have cu : ContDiffOn ℝ 2 f V := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ov]
    exact ⟨fun _ m => ((inc m).1 0).2.differentiableWithinAt,by simp,
      (L.contDiff.comp_contDiffOn cb).congr e⟩
  have lap (x) (hx : x ∈ V) : Δ f x = 0 := by
    have ev : fderiv ℝ f =ᶠ[𝓝 x] L ∘ B := Filter.mem_of_superset (ov.mem_nhds hx) e
    rw [laplacian_eq_sum_fderiv_fderiv,ev.fderiv_eq,
      fderiv_comp x L.differentiableAt ((cb.contDiffAt (ov.mem_nhds hx)).differentiableAt one_ne_zero),L.fderiv]
    have h := v.div_eq_zero x (s hx)
    unfold fieldDiv divOp at h
    change ∑ j, inner ℝ (fderiv ℝ B x (coordVec j)) (coordVec j) = 0
    simpa [coordVec,EuclideanSpace.inner_single_right] using h
  have har : HarmonicOnNhd f V := fun x hx =>
    ⟨cu.contDiffAt (ov.mem_nhds hx),Filter.mem_of_superset (ov.mem_nhds hx) lap⟩
  have grad : EqOn (gradient f) B V := by
    intro x hx
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans ((inc hx).1 v).1
  exact (((analyticOnNhd_gradient har.analyticOnNhd).congr ov grad) y mem).contDiffAt.contDiffWithinAt

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
