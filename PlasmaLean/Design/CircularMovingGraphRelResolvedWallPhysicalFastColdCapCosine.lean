/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapSecants

/-! # A finite cosine estimate from the two-sided ball condition -/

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

theorem Secants.opposite (s : Secants O f K) (l : Level b f) (h : p ∈ frontier O)
    (e : y₀ ∈ frontier O) :
    (2*K⁻¹)^2 ≤ ‖p-y₀‖^2 + 2*(K⁻¹*⟪p-y₀,gradient f p + gradient f y₀⟫) +
      (K⁻¹)^2 * (2+2*⟪gradient f p,gradient f y₀⟫) := by
  have d := inv_pos.mpr s.pos
  have j := (disjoint_ball_ball_iff d d).mp
    (disjoint_left.mpr fun _ i a => (s.balls l e).2 a ((s.balls l h).1 i))
  rw [dist_eq_norm] at j
  rw [two_mul K⁻¹]
  refine (pow_le_pow_left₀ (by positivity) j 2).trans_eq ?_
  rw [show p+K⁻¹ • gradient f p-(y₀+K⁻¹ • (-gradient f y₀)) =
    (p-y₀)+K⁻¹ • (gradient f p + gradient f y₀) from by module,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg d.le,mul_pow,
    norm_add_sq_real,sheet_unit l h,sheet_unit l e]
  ring

theorem Secants.coherent (s : Secants O f K) (l : Level b f)
    (q : t ≤ 1-2*(K*r)^2) : Coherent O f r t := by
  intro z x h i y e j
  have m := s.opposite l h e
  have a := s.opposite l e h
  rw [norm_sub_rev y x,← neg_sub x y,inner_neg_left,add_comm (gradient f y),
    real_inner_comm (gradient f x)] at a
  have k : ‖x-y‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle x z y).trans (by
      rw [dist_comm z y]; linarith only [mem_ball.mp i,mem_ball.mp j])
  have u : 0 < K := s.pos
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (sq_nonneg K)
  field_simp at m a
  linarith only [m,a,v,q]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
