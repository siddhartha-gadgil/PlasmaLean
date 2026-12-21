/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJointConstruction
public import Mathlib.Analysis.Convex.PathConnected

/-! # Closed and open Cartesian tubes around the circular axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

theorem circle_zero_distance : Metric.infDist (circle 0) mirrorAxis = 0 :=
  Metric.infDist_zero_of_mem ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩

theorem tube_compact (ε : ℝ) : IsCompact {x | Metric.infDist x mirrorAxis ≤ ε} := by
  apply (mirrorAxis_compact.cthickening (r := ε)).of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt mirrorAxis) continuous_const)
  intro x hx
  obtain ⟨y,hy,eq⟩ := mirrorAxis_compact.exists_infDist_eq_dist mirrorAxis_nonempty x
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hy (eq.symm.trans_le hx)

theorem tube_domain {ε : ℝ} (he : ε < 1) :
    {x | Metric.infDist x mirrorAxis ≤ ε} ⊆ domain := by
  intro x hx
  obtain ⟨_,⟨t,_,rfl⟩,eq⟩ := mirrorAxis_compact.exists_infDist_eq_dist mirrorAxis_nonempty x
  have lt := (eq.symm.trans_le hx).trans_lt he
  have lt₂ : dist x (circle t)^2 < 1 := by nlinarith [dist_nonneg (x := x) (y := circle t)]
  change 0 < x 0^2 + x 1^2
  by_contra! h
  have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
  have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq] at lt₂
  simp [Fin.sum_univ_three,h₀,h₁,circle,coordVec] at lt₂
  linarith [sin_sq_add_cos_sq t,sq_nonneg (x 2)]

theorem tube_joined {x : Euclid3} {a : ℝ} (hx : Metric.infDist x mirrorAxis < a) :
    JoinedIn {y | Metric.infDist y mirrorAxis < a} (circle 0) x := by
  obtain ⟨y,hy,eq⟩ := mirrorAxis_compact.exists_infDist_eq_dist mirrorAxis_nonempty x
  have pa := Metric.infDist_nonneg.trans_lt hx
  have axis : IsPathConnected mirrorAxis :=
    ((convex_Icc (-π) π).isPathConnected
      (nonempty_Icc.mpr (neg_le_self pi_pos.le))).image
      (continuous_iff_continuousAt.mpr fun t => (circle_deriv t).continuousAt)
  have z : circle 0 ∈ mirrorAxis := ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩
  have b := Metric.mem_ball_self (x := y) pa
  have ball := (convex_ball y a).isPathConnected ⟨y,b⟩
  refine ((axis.joinedIn _ z _ hy).mono ?_).trans
    ((ball.joinedIn _ b _ (eq.symm.trans_lt hx)).mono ?_)
  · intro v hv
    exact (Metric.infDist_zero_of_mem hv).trans_lt pa
  intro v hv
  exact (Metric.infDist_le_dist_of_mem hy).trans_lt hv

end PlasmaLean.Circular.Construction.Flow.PhaseData
