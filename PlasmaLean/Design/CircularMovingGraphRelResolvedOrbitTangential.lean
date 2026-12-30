/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitCorrection

/-! # Linear vanishing of the field component normal to a level surface -/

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

variable {V D : Set Space} {h : Space → ℝ}

theorem tangential_bound (d : IsCompact D) (v : IsOpen V) (k : D ⊆ V)
    (m : ContDiffOn ℝ 1 B V) (b : ∀ x ∈ V, B x ≠ 0) (a : ContDiff ℝ 2 h)
    (e : range K ⊆ D) (s : D ⊆ near_level K h) (n : ∀ z ∈ range K, ⟪B z,gradient h z⟫ = 0) :
    ∃ G ≥ (0:ℝ), ∀ x ∈ D, |⟪B x,gradient h x⟫| ≤ G * ‖B x‖ * |h x| := by
  let g := fun x => ⟪B x,gradient h x⟫ / ‖B x‖
  have j : ContDiffOn ℝ 1 g V := by
    intro x i
    have t := m.contDiffAt (v.mem_nhds i)
    exact ((t.inner ℝ (gradient_test a).1.contDiffAt).div
      (t.norm ℝ (b x i)) (norm_ne_zero_iff.mpr (b x i))).contDiffWithinAt
  obtain ⟨G,q⟩ := smooth_local d v k j
  refine ⟨G,G.coe_nonneg,?_⟩
  intro x hx
  obtain ⟨y,u,r⟩ := interior_subset (s hx)
  have t := (q.dist_le_mul x hx y (e u)).trans (mul_le_mul_of_nonneg_left r G.coe_nonneg)
  have z : g y = 0 := by unfold g; rw [n y u,zero_div]
  rw [z,dist_zero_right,Real.norm_eq_abs] at t
  have i := norm_pos_iff.mpr (b x (k hx))
  unfold g at t
  rw [abs_div,abs_of_pos i,div_le_iff₀ i] at t
  exact t.trans_eq (by ring)

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
