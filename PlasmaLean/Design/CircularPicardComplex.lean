/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardReturn

/-! # Complex extension of a real analytic return map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

open scoped Topology

open Metric

theorem complex_plane_patch {P : Plane → Plane} {z : Plane} (h : AnalyticAt ℝ P z) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : Angles → Angles,
      (∀ w ∈ ball (embedPoint z) r, DifferentiableAt ℂ H w) ∧
      (∀ x ∈ ball z r, H (embedPoint x) = embedPoint (P x)) := by
  obtain ⟨a,ha,A,p⟩ := local_patch (analyticAt_fst.comp h)
  obtain ⟨b,hb,B,q⟩ := local_patch (analyticAt_snd.comp h)
  refine ⟨min a b,lt_min ha hb,fun w => (A w,B w),?_,?_⟩
  · intro w hw
    exact (p.hol w (ball_subset_ball (min_le_left _ _) hw)).prodMk
      (q.hol w (ball_subset_ball (min_le_right _ _) hw))
  · intro x hx
    have mem : embedPoint x ∈ ball (embedPoint z) (min a b) := by
      rw [mem_ball, embed_dist]
      exact mem_ball.mp hx
    exact Prod.ext (p.eq x (ball_subset_ball (min_le_left _ _) mem))
      (q.eq x (ball_subset_ball (min_le_right _ _) mem))

theorem complex_return {p : Poly} (F : Flow p (2*π)) {z : Plane} (hz : z ∈ F.LaunchDomain) :
    ∃ r : ℝ, 0 < r ∧ ∃ H : Angles → Angles,
      (∀ w ∈ ball (embedPoint z) r, DifferentiableAt ℂ H w) ∧
      (∀ x ∈ ball z r, H (embedPoint x) = embedPoint (F.returnMap x)) :=
  complex_plane_patch (F.return_analytic z hz)

end PlasmaLean.Circular.Construction.Flow
