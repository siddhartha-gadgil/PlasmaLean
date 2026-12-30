/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseEstimate

/-! # Local C¹ extensions at a fixed wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

include u in
theorem globalize {Ω : Set Space} {Z : Space → Space}
    (op : IsOpen Ω) (s : closure (Exterior v W) ⊆ Ω)
    (c : ContDiffOn ℝ 1 Z Ω) (wall : ∀ x ∈ frontier W, Z =ᶠ[𝓝 x] 0) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ tsupport Y ⊆ W ∧
      ∀ x ∈ closure (Exterior v W), Y =ᶠ[𝓝 x] Z := by
  classical
  obtain ⟨Y,r,_,h⟩ := cut_regular (compact u) op s (by norm_num) c
  have a (x) (p : x ∈ W) : W.indicator Y =ᶠ[𝓝 x] Y := by
    filter_upwards [u.wall.op.mem_nhds p] with y hy
    exact indicator_of_mem hy _
  have n (x) (p : x ∉ W) : W.indicator Y =ᶠ[𝓝 x] 0 := by
    by_cases q : x ∈ closure W
    · have l : x ∈ closure (Exterior v W) :=
        closure_sdiff ⟨q,fun hx => p (u.gap hx)⟩
      have g := (h x l).trans (wall x (by rw [u.wall.op.frontier_eq]; exact ⟨q,p⟩))
      filter_upwards [g] with y hy
      simp [indicator,hy]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds q] with y hy
    exact indicator_of_notMem (fun k => hy (subset_closure k)) _
  refine ⟨W.indicator Y,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases p : x ∈ W
    · exact r.contDiffAt.congr_of_eventuallyEq (a x p)
    exact contDiffAt_const.congr_of_eventuallyEq (n x p)
  · intro x hx
    exact by_contra fun p => (notMem_tsupport_iff_eventuallyEq.mpr (n x p)) hx
  intro x hx
  by_cases p : x ∈ W
  · exact (a x p).trans (h x hx)
  refine (n x p).trans (wall x ?_).symm
  rw [u.wall.op.frontier_eq]
  exact ⟨closure_mono sdiff_subset hx,p⟩

theorem launch_local {Z Y : Space → Space}
    (e : ∀ x ∈ closure (Exterior v W), Y =ᶠ[𝓝 x] Z)
    (B : Space → Space) :
    frozen Y B =ᵐ[volume.restrict (Exterior v W)] frozen Z B := by
  filter_upwards [ae_restrict_mem (measurableSet_closure (s := Exterior v W)) |>.filter_mono
      (ae_mono (Measure.restrict_mono subset_closure le_rfl))] with x hx
  have d : (fun y => cross (Y y) (B y)) =ᶠ[𝓝 x] fun y => cross (Z y) (B y) := by
    filter_upwards [e x hx] with y hy
    rw [hy]
  simp only [frozen,fieldCurl,d.fderiv_eq]

include u in
theorem label_local {Z Y : Space → Space}
    (e : ∀ x ∈ closure (Exterior v W), Y =ᶠ[𝓝 x] Z) :
    component Ψ o Y = component Ψ o Z := by
  funext z
  have a : movedPoint Ψ o z ∈ Exterior v W := by
    rw [Exterior,← u.outer]
    refine ⟨(face_separation u).2.1 (mem_range_self _),?_⟩
    rintro ⟨w,hw,h⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self z)
      ((show w = o.toTestFace.map z from Ψ.injective h) ▸ hw)
  simp only [component,(e _ (subset_closure a)).eq_of_nhds]

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
