/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCompactMotion

/-! # A uniform spatial jet estimate from a jointly differentiable lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open Frequency Forms Contract
open scoped ContDiff
namespace LiftAudit

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n k : ℕ}
    {D : X →ₗ[ℝ] (Space → Space)} {L : Set Space}

theorem spatial_part (h : ContDiff ℝ n (fun z : X × Space => D z.1 z.2))
    (m : k ≤ n) (x : X) (y : Space) :
    ‖iteratedFDeriv ℝ k (D x) y‖ ≤
      ‖iteratedFDeriv ℝ k (fun z : X × Space => D z.1 z.2) (x,y)‖ *
        ‖ContinuousLinearMap.inr ℝ X Space‖^k := by
  let F : X × Space → Space := fun z => D z.1 z.2
  let g := ContinuousLinearMap.inr ℝ X Space
  have a : ContDiff ℝ n (fun z => F ((x,0) + z)) :=
    h.comp (contDiff_const.add contDiff_id)
  have eq : D x = (fun z => F ((x,0) + z)) ∘ g := by
    ext1 u
    simp [F,g]
  rw [eq,g.iteratedFDeriv_comp_right a y (by exact_mod_cast m),iteratedFDeriv_comp_add_left]
  have j := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k F ((x,0) + g y)) (fun _ => g)
  simpa [g,F] using j

theorem tube_bound (h : ContDiff ℝ n (fun z : X × Space => D z.1 z.2))
    (m : k ≤ n) (c : IsCompact L) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ x ∈ ball (0:X) δ, ∀ y ∈ L,
      ‖iteratedFDeriv ℝ k (D x) y‖ ≤ C := by
  let g := iteratedFDeriv ℝ k (fun z : X × Space => D z.1 z.2)
  have cg : Continuous g := h.continuous_iteratedFDeriv (by exact_mod_cast m)
  obtain ⟨M,b⟩ := (isCompact_singleton (x:=(0:X)) |>.prod c).exists_bound_of_continuousOn
    cg.continuousOn
  have op : IsOpen {z | ‖g z‖ < M+1} := isOpen_lt cg.norm continuous_const
  obtain ⟨V,T,v,_,a,t,e⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=(0:X))) c op (fun z j => (b z j).trans_lt (lt_add_one M))
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp (v.mem_nhds (a (mem_singleton _)))
  refine ⟨r,(M+1) * ‖ContinuousLinearMap.inr ℝ X Space‖^k,p,fun x b' y d => ?_⟩
  exact (spatial_part h m x y).trans (mul_le_mul_of_nonneg_right
    (le_of_lt (show ‖g (x,y)‖ < M+1 from e ⟨u b',t d⟩)) (by positivity))

end LiftAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
