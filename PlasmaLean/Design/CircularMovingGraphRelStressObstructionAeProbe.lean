/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeTangent

/-! # One fixed detector for a boundary blow-up -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

/-- The supporting quadratic gives a fixed unit-scale detector whose
derivative has the correct sign on the whole interior half-space. -/
theorem tangent_probe (hx : X ≠ 0) (m : 0 ≤ M) (p : 0 < δ) :
    ∃ (D : Set Space) (g : Space → ℝ), IsCompact D ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ ball (0:Space) 1 ∧
      (∀ x, 0 ≤ g x) ∧ 0 < (∫ x in D, g x) ∧
      (∀ x ∈ tsupport g, x ∈ D ↔ ⟪X,x⟫ ≤ 0) ∧
      ∀ x ∈ D, ∀ J : Space, ‖J‖ ≤ M → δ ≤ ⟪X,J⟫ →
        g x * (δ/2) ≤ fderiv ℝ g x J := by
  let D := closedBall (0:Space) 2 ∩ {x | ⟪X,x⟫ ≤ 0}
  have d : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have e : (0:Space) ∈ closure (interior D) := by
    have a : Tendsto (fun t : ℝ => t • (-X)) (𝓝[>] 0) (𝓝 0) := by
      have w : Continuous (fun t : ℝ => t • (-X)) := by fun_prop
      simpa using (w.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    apply mem_closure_of_tendsto a
    have q := a.eventually (isOpen_ball.mem_nhds
      (mem_ball_self (x:=(0:Space)) (show (0:ℝ) < 2 by norm_num)))
    filter_upwards [q,eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht h
    have inc : ball (0:Space) 2 ∩ {x | ⟪X,x⟫ < 0} ⊆ D :=
      fun _ j => ⟨ball_subset_closedBall j.1,(show ⟪X,_⟫ < 0 from j.2).le⟩
    apply interior_maximal inc
      (isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
    refine ⟨ht,?_⟩
    simp only [mem_ofPred_eq,real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq]
    exact mul_neg_of_pos_of_neg (mem_Ioi.mp h)
      (neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
  have j (x) (hx : x ∈ D) : 2 * ⟪X,x-(0:Space)⟫ ≤ ‖x-(0:Space)‖^2 := by
    rw [sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx.2).trans (sq_nonneg _)
  obtain ⟨g,c,k,s,n,a,_,u⟩ := edge_probe d e j isOpen_ball (mem_ball_self one_pos) m p one_pos
  refine ⟨D,g,d,c,k,s,n,a,?_,by simpa using u⟩
  intro x h
  exact ⟨fun t => t.2,fun t => ⟨ball_subset_closedBall
    (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) (s h)),t⟩⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
