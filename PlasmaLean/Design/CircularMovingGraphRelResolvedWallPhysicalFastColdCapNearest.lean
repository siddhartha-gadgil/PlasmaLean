/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapCosine

/-! # The nearest frontier point of each exterior centre yields a cap -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem Secants.nearest (s : Secants O f K) (l : Level b f)
    (a : z₀ ∉ O) :
    ∃ p ∈ frontier O, p-z₀ = infDist z₀ O • gradient f p := by
  obtain ⟨R,o⟩ := l.rolling
  obtain ⟨p,h,e⟩ := front o a
  refine ⟨p,h,?_⟩
  rcases (show (0:ℝ) ≤ infDist z₀ O from infDist_nonneg).eq_or_lt with d|d
  · rw [← d,zero_smul,sub_eq_zero]
    exact (dist_eq_zero.mp (d.trans e).symm).symm
  have q := inv_pos.mpr s.pos
  have j := (disjoint_ball_ball_iff d q).mp
    (disjoint_ball_infDist.mono_right (s.balls l h).1)
  rw [e,dist_eq_norm,dist_comm,dist_eq_norm,add_sub_right_comm,norm_sub_rev z₀ p] at j
  have m : ‖K⁻¹ • gradient f p‖ = K⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg q.le,sheet_unit l h,mul_one]
  have g := norm_add_eq_iff_real.mp (le_antisymm (norm_add_le (p-z₀) (K⁻¹ • gradient f p))
    (by rwa [m]))
  rw [m,← dist_eq_norm,dist_comm,← e,smul_comm] at g
  exact smul_right_injective Space q.ne' g

theorem Secants.exterior (s : Secants O f K) (l : Level b f) (a : z₀ ∉ O)
    (d : 0 < r) (k : K*r ≤ 0.001) (h : y₀ ∈ frontier O) (i : y₀ ∈ ball z₀ r) :
    ∃ p n t, Geometry O f z₀ p n r t K := by
  obtain ⟨p,u,c⟩ := s.nearest l a
  have v : infDist z₀ O < r := by
    rw [← infDist_closure]
    exact (infDist_le_dist_of_mem (frontier_subset_closure h)).trans_lt
      (by rw [dist_comm]; exact mem_ball.mp i)
  have j : p ∈ ball z₀ r := by
    rw [mem_ball,dist_eq_norm,c,norm_smul,Real.norm_of_nonneg infDist_nonneg,
      sheet_unit l u,mul_one]
    exact v
  refine ⟨p,gradient f p,infDist z₀ O / r,d,⟨div_nonneg infDist_nonneg d.le,
    (div_lt_one d).mpr v⟩,sheet_unit l u,by rwa [mul_div_cancel₀ _ d.ne'],
    s.pos.le,k,fun y e _ => s.plasma l u y e,?_⟩
  intro y e m
  have t := (abs_le.mp (s.bound p u y e)).2
  have w := (abs_le.mp (s.bound y e p u)).1
  rw [norm_sub_rev p y,← neg_sub y p,inner_neg_right,real_inner_comm] at w
  rw [real_inner_comm]
  have q : 1/2 ≤ 1 - 2*(K*r)^2 := by
    have a := mul_pos s.pos d
    nlinarith only [k,a]
  exact ⟨t,by linarith only [w],s.coherent l q z₀ p u j y e m⟩

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
