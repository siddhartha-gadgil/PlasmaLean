/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressPhysics

/-! # Uniform control of anisotropy by the actual kinetic pressure trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- A diagonal bound for a symmetric form gives the sharp norm bound for
each row, in particular when the coefficient vanishes. -/
theorem norm_of_diag {T : Space →ₗ[ℝ] Space} {A : ℝ}
    (s : ∀ e t, ⟪T e,t⟫ = ⟪e,T t⟫) (b : ∀ e, |⟪T e,e⟫| ≤ A * ‖e‖^2)
    (e : Space) : ‖T e‖ ≤ A * ‖e‖ := by
  have h (y : Space) : 2*⟪T e,y⟫ ≤ A*(‖e‖^2+‖y‖^2) := by
    have p := (abs_le.mp (b (e+y))).2
    have n := (abs_le.mp (b (e-y))).1
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,s y e,
      real_inner_comm (T e) y,norm_add_sq_real] at p
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,s y e,
      real_inner_comm (T e) y,norm_sub_sq_real] at n
    linarith
  by_cases z : T e = 0
  · rw [z,norm_zero]
    exact mul_nonneg ((abs_nonneg _).trans (trace_bound b)) (norm_nonneg _)
  have pt := norm_pos_iff.mpr z
  have pe : 0 < ‖e‖ := norm_pos_iff.mpr (fun t => z (by rw [t,map_zero]))
  have m := h ((‖e‖ / ‖T e‖) • T e)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos pe pt),div_mul_cancel₀ _ pt.ne',sq ‖T e‖,← mul_assoc (‖e‖/‖T e‖),
    div_mul_cancel₀ _ pt.ne'] at m
  apply le_of_mul_le_mul_left _ pe
  linarith

def particleTrace (F : PhasePoint → ℝ) := ∑ i, ⟪particleRow F (frame i),frame i⟫

theorem trace_identity {F : PhasePoint → ℝ} {p : ℝ} {T : Space →ₗ[ℝ] Space}
    (h : ∀ e, particleRow F e = p • e + T e) : particleTrace F = 3*(p+thirdTrace T) := by
  simp [particleTrace,h,inner_add_left,real_inner_smul_left,
    frame.orthonormal.1,Finset.sum_add_distrib,thirdTrace]
  ring

theorem anisotropy {F : PhasePoint → ℝ} {p η : ℝ} {T : Space →ₗ[ℝ] Space}
    (h : ∀ e, particleRow F e = p • e + T e)
    (s : ∀ e t, ⟪T e,t⟫ = ⟪e,T t⟫)
    (b : ∀ e, |⟪T e,e⟫| ≤ η * p * ‖e‖^2) (a : 0 ≤ p)
    (i : 0 ≤ η) (j : η ≤ 1/2) :
    3/2*p ≤ particleTrace F ∧ particleTrace F ≤ 9/2*p ∧
    ∀ e, ‖particleRow F e - (particleTrace F/3) • e‖ ≤ 2 * η * particleTrace F * ‖e‖ := by
  have t := trace_bound b
  obtain ⟨l,u⟩ := abs_le.mp t
  have q := mul_le_mul_of_nonneg_right j a
  have v := trace_identity h
  have d : 3/2*p ≤ particleTrace F := by linarith
  refine ⟨d,by linarith,?_⟩
  intro e
  have w : particleRow F e - (particleTrace F/3) • e = T e - thirdTrace T • e := by
    rw [h,v,show 3*(p+thirdTrace T)/3 = p+thirdTrace T by ring,add_smul]
    abel
  rw [w]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (norm_of_diag s b e) (mul_le_mul_of_nonneg_right t (norm_nonneg e))).trans
  rw [← add_mul,← two_mul,← mul_assoc]
  gcongr
  linarith

/-- Uniform in position, also at the edge and in the vacuum. The estimate
is in operator norm and uses the trace of the same six-species integral. -/
theorem physical_anisotropy (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (p : 0 < w) (l : 0 < L) (s : Correction J (w/L) M S)
    (m : 0 < M) (j : M * (w/L) ≤ 1/2) (x : Space) :
    let F : PhasePoint → ℝ := fun y => launch z q (J.state w L S) (x,y)
    let P := J.pressure (w/L) (L⁻¹ • x)
    3/2 * P ≤ particleTrace F ∧ particleTrace F ≤ 9/2 * P ∧
    ∀ e, ‖particleRow F e - (particleTrace F/3) • e‖ ≤
      2 * (M * (w/L)) * particleTrace F * ‖e‖ := by
  have hp := mul_pos m (div_pos p l)
  have h := (abs_nonneg _).trans (trace_bound (s.bound (L⁻¹ • x)))
  exact anisotropy (physical_moments d p l s x).2.2.2 (s.symmetric _) (s.bound _)
    (nonneg_of_mul_nonneg_right h hp) hp.le j

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
